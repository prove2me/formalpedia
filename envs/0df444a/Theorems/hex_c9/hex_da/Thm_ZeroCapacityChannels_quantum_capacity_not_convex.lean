-- Prove2me | Theorems.hex_c9.hex_da.Thm_ZeroCapacityChannels_quantum_capacity_not_convex
-- name    : ZeroCapacityChannels.quantum_capacity_not_convex
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:47.910337+00:00
-- url     : https://prove2.me/theorems/c9da9411-6afc-5d56-a121-20d63000d105
-- title:
--   Main result — the quantum capacity is not convex: $Q(M_p)>pQ(N_H\otimes|0\rangle\langle0|)+(1-p)Q(A_e\otimes|1\rangle\langle1|)$ for $0<p<I/(c+I)$
-- statement:
--   Let $N_H:A\to B$ be a private Horodecki channel with environment $E$, $c=\log_2|E|$, and $A_e$ the 50% erasure channel on an input $C\simeq A$. Let $\rho^{AC}$ be a state, symmetric under interchanging $A$ and $C$, with
--   $$I:=I_c(N_H\otimes A_e,\rho^{AC})>0 .$$
--   Then for every $p$ with $0<p<\dfrac{I}{c+I}$, the flagged mixture $M_p=pN_H\otimes|0\rangle\langle0|+(1-p)A_e\otimes|1\rangle\langle1|$ satisfies:
--   - $I_c(M_p\otimes M_p,\rho^{AC})>0$, hence $Q(M_p)>0$;
--   - its components $M_1=N_H\otimes|0\rangle\langle0|$ and $M_0=A_e\otimes|1\rangle\langle1|$ have zero quantum capacity;
--   - so $Q(M_p)>p\,Q(N_H\otimes|0\rangle\langle0|)+(1-p)\,Q(A_e\otimes|1\rangle\langle1|)$.
--
--   The quantum capacity is therefore not a convex function of the channel.
--
--   Differences from the source:
--   - reading: 'Q is not convex' / 'their convex combination M_p has a positive capacity' although the components are zero-capacity channels → explicit clauses 0 < Q(M_p), Q(M_1) = Q(M_0) = 0 and p Q(M_1) + (1 − p) Q(M_0) < Q(M_p); reason: this strict inequality is the failure of convexity along the mixture the page constructs
--   - encoding: M_p = p N_H ⊗ |0⟩⟨0| + (1 − p) A_e ⊗ |1⟩⟨1| (flag qubit tensored onto outputs of possibly different dimension) → flaggedMixture N (halfErasure a) p with output B ⊕ (C ⊕ |e⟩): the inl block is flag 0, the inr block flag 1; p ∈ unitInterval; reason: two orthogonal blocks are exactly X ⊗ |0⟩⟨0| + Y ⊗ |1⟩⟨1| embedded in a common space; same entropies
--   - encoding: the input A of N_H and the input C of A_e have the same dimension; 'identifying A ≃ C' → N_H and A_e = halfErasure a share the input index type a; reason: any two spaces of equal dimension are identified by a basis choice, as the page does
--   - encoding: c = log₂|E| for the environment E of N_H → Real.logb 2 (Fintype.card N.ι), E the Kraus index of the given Kraus family; reason: the page's bound uses only that E is the environment of some dilation; the Kraus-built dilation is one, and the statement holds for every Kraus family
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Main result: the quantum capacity is not convex (SOM pp. 5-6)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
import Definitions.hex_81.hex_3a.Def_ZeroCapacityChannels_flaggedMixture

/-!
Smith, Yard, arXiv:0807.4935v2, SOM pp. 5–6 (PDF 19–20), "Nonconvexity of quantum capacity": "Fix
a private Horodecki channel `N_H` and a 50%-erasure channel `A_e` such that the input `A` to
`N_H` and the input `C` to `A_e` have the same dimension, and such that there is a state
`ρ^{AC}` which is symmetric under interchanging `A` and `C` satisfying
`Ic(N_H ⊗ A_e, ρ^{AC}) > 0`. … Although `M_p` is a convex combination of the zero-capacity
channels `N_H ⊗ |0⟩⟨0|` and `A_e ⊗ |1⟩⟨1|`, we will show that for small enough values of `p`,
their convex combination `M_p` has a positive capacity. … Simple algebra reveals that
`Ic(M_p ⊗ M_p, ρ^{AC}) > 0` for all `p` satisfying
`0 < p < Ic(N_H ⊗ A_e, ρ^{AC}) / (c + Ic(N_H ⊗ A_e, ρ^{AC}))`." Main text p. 7: "the quantum
capacity is not a convex function of the channel".
-/

namespace ZeroCapacityChannels

/-- **Main result (SOM pp. 5–6): the quantum capacity is not convex.** Let `N_H : A → B` be a
private Horodecki channel with environment `E` (Kraus index, `c = log₂ |E|`), `A_e` the 50%
erasure channel on the same input `A ≅ C`, and `ρ^{AC}` a state symmetric under interchanging
`A` and `C` with `I := Ic(N_H ⊗ A_e, ρ^{AC}) > 0`. Then for every `p` with `0 < p < I/(c + I)`,
the flagged mixture `M_p = p N_H ⊗ |0⟩⟨0| + (1−p) A_e ⊗ |1⟩⟨1|` has
`Ic(M_p ⊗ M_p, ρ^{AC}) > 0` and `Q(M_p) > 0`, while its two components `M_1 = N_H ⊗ |0⟩⟨0|` and
`M_0 = A_e ⊗ |1⟩⟨1|` have zero quantum capacity; so
`Q(M_p) > p Q(N_H ⊗ |0⟩⟨0|) + (1−p) Q(A_e ⊗ |1⟩⟨1|)`: `Q` is not convex. -/
theorem quantum_capacity_not_convex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : WildeQIT.QChannel a b) (hN : IsPrivateHorodecki N)
    (ρ : Matrix (a × a) (a × a) ℂ) (hρ : IsDensity ρ) (hsym : IsSwapSymmetric ρ)
    (hI : 0 < coherentInfo (tensorChannel N (halfErasure a)) ρ) (p : unitInterval)
    (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < coherentInfo (tensorChannel N (halfErasure a)) ρ /
      (Real.logb 2 (Fintype.card N.ι) + coherentInfo (tensorChannel N (halfErasure a)) ρ)) :
    0 < coherentInfo (tensorChannel (flaggedMixture N (halfErasure a) p)
        (flaggedMixture N (halfErasure a) p)) ρ ∧
      0 < Q (flaggedMixture N (halfErasure a) p) ∧
      Q (flaggedMixture N (halfErasure a) 1) = 0 ∧
      Q (flaggedMixture N (halfErasure a) 0) = 0 ∧
      (p : ℝ) * Q (flaggedMixture N (halfErasure a) 1) +
          (1 - (p : ℝ)) * Q (flaggedMixture N (halfErasure a) 0) <
        Q (flaggedMixture N (halfErasure a) p) := by sorry

end ZeroCapacityChannels
