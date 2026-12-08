-- Prove2me | Theorems.hex_bb.hex_00.Thm_ApproxDegradable_corollary_A_4
-- name    : ApproxDegradable.corollary_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:48.199582+00:00
-- url     : https://prove2.me/theorems/bb00d6d5-b99e-51a3-bf5a-f77c38c99c0f
-- title:
--   Corollary A.4: $Q(\Phi)\le P(\Phi)\le2\varepsilon\log|B|+2(2+\varepsilon)h(\frac\varepsilon{2+\varepsilon})$
-- statement:
--   Let $\Phi:S(A)\to S(B)$ be $\varepsilon$-close-anti-degradable: $\|\Phi-\Xi\|_\diamond\le\varepsilon$ for an anti-degradable channel $\Xi:S(A)\to S(B)$. Then
--   $$Q(\Phi)\le P(\Phi)\le2\varepsilon\log|B|+2(2+\varepsilon)h\Big(\frac\varepsilon{2+\varepsilon}\Big).$$
--   Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: ε ≥ 0 (implicit) → no hypothesis on ε beyond ‖Φ − Ξ‖⋄ ≤ ε; reason: ε ≥ 0 follows from the nonnegativity of the diamond norm
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Corollary A.4, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

/-- **Corollary A.4** (Properties of ε-close-anti-degradable channels), arXiv:1412.0980v3, p. 19.
If `‖Φ − Ξ‖⋄ ≤ ε` for an anti-degradable channel `Ξ : S(A) → S(B)`, then
`Q(Φ) ≤ P(Φ) ≤ 2ε log|B| + 2(2 + ε) h(ε/(2+ε))`. Logarithms base 2. -/
theorem corollary_A_4 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Φ Ξ : QChannel a b) (hΞ : IsAntiDegradable Ξ) (ε : ℝ) (hclose : diamondNorm Φ Ξ ≤ ε) :
    Q Φ ≤ P Φ ∧
      P Φ ≤ 2 * ε * Real.logb 2 (Fintype.card b : ℝ) + 2 * (2 + ε) * binEnt (ε / (2 + ε)) := by sorry

end ApproxDegradable
