-- Prove2me | Theorems.hex_a0.hex_10.Thm_ApproxDegradable_proposition_A_2
-- name    : ApproxDegradable.proposition_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:48.251517+00:00
-- url     : https://prove2.me/theorems/a010fb17-9109-5a69-b54d-bf8b7517be4c
-- title:
--   Proposition A.2 (Properties of $\varepsilon$-close-degradable channels): $Q(\Phi)$ and $P(\Phi)$ are close to $Q^{(1)}(\Psi)$
-- statement:
--   Let $\Phi:S(A)\to S(B)$ be $\varepsilon$-close-degradable with respect to a degradable channel $\Psi:S(A)\to S(B)$, i.e. $\|\Phi-\Psi\|_\diamond\le\varepsilon$. Then
--   (i) $|Q(\Phi)-Q^{(1)}(\Psi)|\le\varepsilon\log|B|+(2+\varepsilon)h\big(\frac\varepsilon{2+\varepsilon}\big)$ and
--   (ii) $|P(\Phi)-Q^{(1)}(\Psi)|\le2\varepsilon\log|B|+2(2+\varepsilon)h\big(\frac\varepsilon{2+\varepsilon}\big)$. Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: ε ≥ 0 (implicit) → no hypothesis on ε beyond ‖Φ − Ψ‖⋄ ≤ ε; reason: ε ≥ 0 follows from the nonnegativity of the diamond norm; only h(ε/(2+ε)) occurs, with argument in [0, 1)
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Proposition A.2, p. 18 (PDF 18)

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

/-- **Proposition A.2** (Properties of ε-close-degradable channels), arXiv:1412.0980v3, p. 18.
If `‖Φ − Ψ‖⋄ ≤ ε` for a degradable channel `Ψ : S(A) → S(B)`, then
(i) `|Q(Φ) − Q⁽¹⁾(Ψ)| ≤ ε log|B| + (2 + ε) h(ε/(2+ε))` and
(ii) `|P(Φ) − Q⁽¹⁾(Ψ)| ≤ 2ε log|B| + 2(2 + ε) h(ε/(2+ε))`. Logarithms base 2. -/
theorem proposition_A_2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Φ Ψ : QChannel a b) (hΨ : IsDegradable Ψ) (ε : ℝ) (hclose : diamondNorm Φ Ψ ≤ ε) :
    |Q Φ - Q1 Ψ| ≤ ε * Real.logb 2 (Fintype.card b : ℝ) + (2 + ε) * binEnt (ε / (2 + ε)) ∧
    |P Φ - Q1 Ψ| ≤
      2 * ε * Real.logb 2 (Fintype.card b : ℝ) + 2 * (2 + ε) * binEnt (ε / (2 + ε)) := by sorry

end ApproxDegradable
