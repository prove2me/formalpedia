-- Prove2me | Theorems.hex_75.hex_9c.Thm_ApproxDegradable_proposition_3_2
-- name    : ApproxDegradable.proposition_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:44.026607+00:00
-- url     : https://prove2.me/theorems/759cbfc3-02b1-5a19-85b3-299d4c60d321
-- title:
--   Proposition 3.2 (corrected: $t=\min(\varepsilon/2,1-1/|E|)$): $|Q^{(1)}(\Phi)-U_\Xi(\Phi)|\le t\log(|E|-1)+h(t)$
-- statement:
--   Let $\Phi:S(A)\to S(B)$ have a Stinespring dilation with environment $E$, and let $\Xi:S(B)\to S(E)$ be a degrading channel with $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon$, $\varepsilon\le2$. Then
--   $$|Q^{(1)}(\Phi)-U_\Xi(\Phi)|\le t\log(|E|-1)+h(t),\qquad t=\min\Big(\frac\varepsilon2,\,1-\frac1{|E|}\Big).$$
--   For $\varepsilon\le2-2/|E|$ this is the printed bound $\frac\varepsilon2\log(|E|-1)+h(\frac\varepsilon2)$. Logarithms base 2.
--
--   Differences from the source:
--   - correction: |Q⁽¹⁾(Φ) − U_Ξ(Φ)| ≤ (ε/2) log(|E| − 1) + h(ε/2) → |Q⁽¹⁾(Φ) − U_Ξ(Φ)| ≤ t log(|E| − 1) + h(t) with t = min(ε/2, 1 − 1/|E|); reason: the printed bound is false for ε/2 > 1 − 1/|E|: for |A| = |B| = |E| = 2, V|i⟩ = |i⟩_B|i⟩_E (Φ = Φc = complete dephasing), Ξ = replacement by |0⟩⟨0| (W|b⟩ = |0⟩|b⟩), ε = 2 ≥ ‖Φc − Ξ∘Φ‖⋄, one has Q⁽¹⁾(Φ) = 0 and U_Ξ(Φ) = max_ρ H(diag ρ) = 1 while the printed bound is log 1 + h(1) = 0. The proof applies the quoted Lemma 2.2 with an upper bound ε/2 on the trace distance, but t ↦ t log(d−1) + h(t) decreases beyond 1 − 1/d; Audenaert's bound at the exact trace distance T ≤ ε/2, monotone on [0, 1 − 1/d] and at most log d, gives the corrected bound, which equals the printed one for ε ≤ 2 − 2/|E| and excludes no case
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: U_Ξ(Φ) = max_ρ H(F|Ẽ)_ω with ω_{EẼF} = (W ⊗ 1)VρV†(W ⊗ 1)† (5) → UXi N Ξ = ⨆_ρ [H(ẼF) − H(Ẽ)] of ω_{ẼF} = stinespringState Ξ (N.apply ρ) = W Φ(ρ) W†, W the Kraus dilation of Ξ (environment F = Ξ.ι); reason: H(F|Ẽ) depends only on the marginal ω_{ẼF} = tr_E ω_{EẼF} = W Φ(ρ) W†
--   - reading: "choose Stinespring isometric dilations V : A ↪ B ⊗ E and W : B ↪ Ẽ ⊗ F" (p. 5) → the statement holds for every dilation V of Φ (every Kraus family N; |E| its environment) and for the dilation W of Ξ given by its Kraus family (any Kraus family of Ξ); reason: strongest reading of "choose": the bound is claimed for whatever dilations were chosen
--   - encoding: ε with h(ε/2) occurring, h defined on [0, 1] (ε ≥ 0 implicit) → hypothesis ε ≤ 2; ε ≥ 0 follows from the diamond-norm hypothesis since the diamond norm is nonnegative; reason: h(ε/2) is defined only for ε ≤ 2, and every channel is ε-degradable for some ε ∈ [0, 2] (p. 5; channel distances are ≤ 2), so every printed instance is kept
--   - generalization: log(|E| − 1), undefined for |E| = 1 → Real.logb 2 (|E| − 1) = 0 at |E| = 1 (there t = 0 and the bound is 0); reason: the Lean statement also covers |E| = 1 and specializes to the (corrected) statement for |E| ≥ 2
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Proposition 3.2, p. 5 (PDF 5)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_df.hex_2f.Def_ApproxDegradable_UXi

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

open Classical in
/-- **Proposition 3.2** (corrected), arXiv:1412.0980v3, p. 5. If `Φ` (environment `E`) is
`ε`-degradable with degrading channel `Ξ : S(B) → S(E)`, `ε ≤ 2`, then
`|Q⁽¹⁾(Φ) − U_Ξ(Φ)| ≤ t log(|E|−1) + h(t)` with `t = min(ε/2, 1 − 1/|E|)`. For
`ε ≤ 2 − 2/|E|` this is the printed bound `(ε/2) log(|E|−1) + h(ε/2)`; the printed bound is false
for larger `ε` (counterexample: qubit dephasing with the replace-by-`|0⟩` degrader at `ε = 2`). -/
theorem proposition_3_2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel b N.ι) (ε : ℝ) (hε2 : ε ≤ 2)
    (hdeg : diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε) :
    |Q1 N - UXi N Ξ| ≤
      min (ε / 2) (1 - 1 / (Fintype.card N.ι : ℝ)) * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) +
        binEnt (min (ε / 2) (1 - 1 / (Fintype.card N.ι : ℝ))) := by sorry

end ApproxDegradable
