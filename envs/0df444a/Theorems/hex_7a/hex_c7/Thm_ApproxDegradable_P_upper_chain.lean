-- Prove2me | Theorems.hex_7a.hex_c7.Thm_ApproxDegradable_P_upper_chain
-- name    : ApproxDegradable.P_upper_chain
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:41.907999+00:00
-- url     : https://prove2.me/theorems/7ac7dba7-f1cd-51ec-b077-035c3627f281
-- title:
--   Unnumbered display, p. 6: $P(\Phi)\le P^{(1)}+a+3\delta\le Q^{(1)}+2a+4\delta\le Q+3a+5\delta\le U_\Xi+3a+6\delta$
-- statement:
--   Under the hypotheses of Theorem 3.4 ($\Phi:S(A)\to S(B)$ with environment $E$, degrading channel $\Xi:S(B)\to S(E)$, $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon\le2$), with $\delta=\varepsilon\log|E|+\left(1+\frac\varepsilon2\right)h\!\left(\frac{\varepsilon}{2+\varepsilon}\right)$:
--   $$\begin{aligned}P(\Phi)&\le P^{(1)}(\Phi)+\tfrac\varepsilon2\log(|E|-1)+h(\tfrac\varepsilon2)+3\delta\\&\le Q^{(1)}(\Phi)+\varepsilon\log(|E|-1)+2h(\tfrac\varepsilon2)+4\delta\\&\le Q(\Phi)+\tfrac{3\varepsilon}2\log(|E|-1)+3h(\tfrac\varepsilon2)+5\delta\\&\le U_\Xi(\Phi)+\tfrac{3\varepsilon}2\log(|E|-1)+3h(\tfrac\varepsilon2)+6\delta.\end{aligned}$$
--   Each link of the chain is asserted (first bound on $P$ and the three comparisons). Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: U_Ξ(Φ) = max_ρ H(F|Ẽ)_ω with ω_{EẼF} = (W ⊗ 1)VρV†(W ⊗ 1)† (5) → UXi N Ξ = ⨆_ρ [H(ẼF) − H(Ẽ)] of ω_{ẼF} = stinespringState Ξ (N.apply ρ) = W Φ(ρ) W†, W the Kraus dilation of Ξ (environment F = Ξ.ι); reason: H(F|Ẽ) depends only on the marginal ω_{ẼF} = tr_E ω_{EẼF} = W Φ(ρ) W†
--   - reading: "choose Stinespring isometric dilations V : A ↪ B ⊗ E and W : B ↪ Ẽ ⊗ F" (p. 5) → the statement holds for every dilation V of Φ (every Kraus family N; |E| its environment) and for the dilation W of Ξ given by its Kraus family (any Kraus family of Ξ); reason: strongest reading of "choose": the bound is claimed for whatever dilations were chosen
--   - encoding: ε with h(ε/2) occurring, h defined on [0, 1] (ε ≥ 0 implicit) → hypothesis ε ≤ 2; ε ≥ 0 follows from the diamond-norm hypothesis since the diamond norm is nonnegative; reason: h(ε/2) is defined only for ε ≤ 2, and every channel is ε-degradable for some ε ∈ [0, 2] (p. 5; channel distances are ≤ 2), so every printed instance is kept
--   - generalization: log(|E| − 1), undefined for |E| = 1 → Real.logb 2 (|E| − 1), which is 0 at |E| = 1; reason: the Lean statement also covers |E| = 1 (where Φc is trivial) and specializes to the printed statement for every |E| ≥ 2
--   - reading: a displayed chain x ≤ y ≤ z ≤ w ≤ v → the conjunction x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v; reason: a chain asserts every link; the bounds of P by each later term follow by transitivity
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Unnumbered display, p. 6 (combined upper bounds on P), p. 6 (PDF 6)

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
/-- **Unnumbered display, p. 6** (combined upper bounds on `P`), arXiv:1412.0980v3. Under the
hypotheses of Theorem 3.4, with `δ = ε log|E| + (1 + ε/2) h(ε/(2+ε))`,
`P ≤ R1 ≤ R2 ≤ R3 ≤ R4` where `R1 = P⁽¹⁾ + (ε/2) log(|E|−1) + h(ε/2) + 3δ`,
`R2 = Q⁽¹⁾ + ε log(|E|−1) + 2h(ε/2) + 4δ`, `R3 = Q + (3ε/2) log(|E|−1) + 3h(ε/2) + 5δ`,
`R4 = U_Ξ(Φ) + (3ε/2) log(|E|−1) + 3h(ε/2) + 6δ`; every link of the chain is asserted. -/
theorem P_upper_chain {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel b N.ι) (ε : ℝ) (hε2 : ε ≤ 2)
    (hdeg : diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε) :
    P N ≤ P1 N + ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + binEnt (ε / 2) +
        3 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 3 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ∧
    P1 N + ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + binEnt (ε / 2) +
        3 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 3 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ≤
      Q1 N + ε * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + 2 * binEnt (ε / 2) +
        4 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 4 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ∧
    Q1 N + ε * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + 2 * binEnt (ε / 2) +
        4 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 4 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ≤
      Q N + 3 * ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + 3 * binEnt (ε / 2) +
        5 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 5 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ∧
    Q N + 3 * ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + 3 * binEnt (ε / 2) +
        5 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 5 * (1 + ε / 2) * binEnt (ε / (2 + ε)) ≤
      UXi N Ξ + 3 * ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + 3 * binEnt (ε / 2) +
        6 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 6 * (1 + ε / 2) * binEnt (ε / (2 + ε)) := by sorry

end ApproxDegradable
