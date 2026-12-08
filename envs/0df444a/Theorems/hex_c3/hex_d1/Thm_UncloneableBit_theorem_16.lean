-- Prove2me | Theorems.hex_c3.hex_d1.Thm_UncloneableBit_theorem_16
-- name    : UncloneableBit.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:32.029587+00:00
-- url     : https://prove2.me/theorems/c3d13277-8e2b-5a6e-a075-853b870ccd6f
-- title:
--   Theorem 16: invariant strategies with $\pi_B=U^{\otimes m}\otimes\overline U^{\otimes n}$ win the Haar-measure MoE game with probability $\le\frac12+\frac{2(m+n+1)^2}d$
-- statement:
--   For every even $d=2k\ge2$ and all $m,n\in\mathbb N$: let $S$ be a strategy for the $d$-dimensional Haar-measure MoE game in which Bob holds $(\mathbb C^d)^{\otimes m}\otimes(\mathbb C^d)^{\otimes n}$, Charlie holds $\mathbb C^c$ for some $c\in\mathbb N$, the shared state $\rho_{ABC}$ is arbitrary, and $S$ is unitarily invariant with Bob's representation $\pi_B(U)=U^{\otimes m}\otimes\overline U^{\otimes n}$ and some continuous unitary representation $\pi_C$ for Charlie. Then $w(G,S)\le\frac12+\frac{2(m+n+1)^2}d$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - encoding: finite-dimensional registers H_B, H_C (p. 22) → Fin b, Fin c for b, c ∈ ℕ; reason: every finite-dimensional Hilbert space is ℂ^b for some b; all dimensions are quantified
--   - encoding: the d-dimensional Haar-measure MoE game (defined in prose as the dual of Q_{U(d),2}) → Alice's projector A^U_x = Ū(|x⟩⟨x| ⊗ I)Uᵀ, questions Haar distributed; reason: the Choi-duality convention, under which ρ_ABC intertwines Ū ⊗ π_B(U) ⊗ π_C(U) as in the proof (p. 15); the convention UA_xU† gives the same theorem after U ↦ Ū, which preserves the Haar measure and swaps m, n in a bound symmetric in m, n
--   - encoding: POVMs {B^θ_x}, {C^θ_x} for each question θ → POVM families with entrywise measurable dependence on θ (fields of MoEStrategy); reason: Eq. (4) integrates over θ; for an invariant strategy U ↦ π(U)B^I_xπ(U)† is continuous, so the condition excludes no strategy of the theorem
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Theorem 16, p. 15

import Mathlib
import Definitions.hex_fc.hex_66.Def_UncloneableBit_MoE

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Theorem 16, arXiv:2603.08916v2, p. 15: let `S` be a unitarily invariant strategy for the
`d`-dimensional Haar-measure MoE game (`d = 2k`) in which Bob's register is
`(ℂ^d)^{⊗m} ⊗ (ℂ^d)^{⊗n}` with representation `π_B(U) = U^{⊗m} ⊗ Ū^{⊗n}`, Charlie's register is
any `ℂ^c` with any continuous unitary representation `π_C`, and the shared state is arbitrary.
Then `w(G, S) ≤ 1/2 + 2(m + n + 1)²/d`. -/
theorem theorem_16 (k : ℕ) (hk : 1 ≤ k) (m n c : ℕ)
    (S : MoEStrategy (haarGame k) ((Fin m → Fin 2 × Fin k) × (Fin n → Fin 2 × Fin k)) (Fin c))
    (πC : Matrix.unitaryGroup (Fin 2 × Fin k) ℂ → Matrix (Fin c) (Fin c) ℂ)
    (hπC : IsUnitaryRep πC) (hS : S.IsInvariantWith (tensorRep (Fin 2 × Fin k) m n) πC) :
    winProb S ≤ 1 / 2 + 2 * ((m + n + 1 : ℕ) : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ) := by sorry

end UncloneableBit
