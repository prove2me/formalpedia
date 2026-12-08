-- Prove2me | Theorems.hex_7d.hex_8a.Thm_ApproxDegradable_theorem_3_4
-- name    : ApproxDegradable.theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:59.620073+00:00
-- url     : https://prove2.me/theorems/7d8ae28a-65ca-5072-a01b-ddf1a686c575
-- title:
--   Theorem 3.4 (Properties of $\varepsilon$-degradable channels): clauses (i)-(iv)
-- statement:
--   Let $\Phi:S(A)\to S(B)$ be a channel with a Stinespring dilation $V$ (environment $E$) that is $\varepsilon$-degradable with degrading channel $\Xi:S(B)\to S(E)$ (dilation $W$): $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon$, $\varepsilon\le2$. Let $\delta=\varepsilon\log|E|+\left(1+\frac\varepsilon2\right)h\!\left(\frac{\varepsilon}{2+\varepsilon}\right)$. Then
--   (i) $Q^{(1)}(\Phi)\le Q(\Phi)\le Q^{(1)}(\Phi)+\frac\varepsilon2\log(|E|-1)+h(\frac\varepsilon2)+\delta$,
--   (ii) $Q(\Phi)\le U_\Xi(\Phi)+\delta$,
--   (iii) $P^{(1)}(\Phi)\le P(\Phi)\le P^{(1)}(\Phi)+\frac\varepsilon2\log(|E|-1)+h(\frac\varepsilon2)+3\delta$,
--   (iv) $Q^{(1)}(\Phi)\le P^{(1)}(\Phi)\le Q^{(1)}(\Phi)+\frac\varepsilon2\log(|E|-1)+h(\frac\varepsilon2)+\delta$.
--   Logarithms base 2; $Q^{(1)}$, $Q$, $P^{(1)}$, $P$ are the formulas (1)-(4) and $U_\Xi(\Phi)$ is Eq. (5).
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
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Theorem 3.4, p. 6 (PDF 6)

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
/-- **Theorem 3.4** (Properties of ε-degradable channels), arXiv:1412.0980v3, p. 6. Let
`Φ : S(A) → S(B)` with Stinespring dilation `V` (environment `E`, `|E| = card N.ι`) be
`ε`-degradable with degrading channel `Ξ : S(B) → S(E)` (dilation `W`), `‖Φc − Ξ ∘ Φ‖⋄ ≤ ε`,
`ε ≤ 2`. With `δ = ε log|E| + (1 + ε/2) h(ε/(2+ε))`:
(i) `Q⁽¹⁾ ≤ Q ≤ Q⁽¹⁾ + (ε/2) log(|E|−1) + h(ε/2) + δ`; (ii) `Q ≤ U_Ξ(Φ) + δ`;
(iii) `P⁽¹⁾ ≤ P ≤ P⁽¹⁾ + (ε/2) log(|E|−1) + h(ε/2) + 3δ`;
(iv) `Q⁽¹⁾ ≤ P⁽¹⁾ ≤ Q⁽¹⁾ + (ε/2) log(|E|−1) + h(ε/2) + δ`. Logarithms base 2. -/
theorem theorem_3_4 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel b N.ι) (ε : ℝ) (hε2 : ε ≤ 2)
    (hdeg : diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε) :
    (Q1 N ≤ Q N ∧
      Q N ≤ Q1 N + ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + binEnt (ε / 2) +
        ε * Real.logb 2 (Fintype.card N.ι : ℝ) + (1 + ε / 2) * binEnt (ε / (2 + ε))) ∧
    (Q N ≤ UXi N Ξ + ε * Real.logb 2 (Fintype.card N.ι : ℝ) +
        (1 + ε / 2) * binEnt (ε / (2 + ε))) ∧
    (P1 N ≤ P N ∧
      P N ≤ P1 N + ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + binEnt (ε / 2) +
        3 * ε * Real.logb 2 (Fintype.card N.ι : ℝ) + 3 * (1 + ε / 2) * binEnt (ε / (2 + ε))) ∧
    (Q1 N ≤ P1 N ∧
      P1 N ≤ Q1 N + ε / 2 * Real.logb 2 ((Fintype.card N.ι : ℝ) - 1) + binEnt (ε / 2) +
        ε * Real.logb 2 (Fintype.card N.ι : ℝ) + (1 + ε / 2) * binEnt (ε / (2 + ε))) := by sorry

end ApproxDegradable
