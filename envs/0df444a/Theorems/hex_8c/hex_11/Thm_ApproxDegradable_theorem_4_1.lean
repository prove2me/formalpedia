-- Prove2me | Theorems.hex_8c.hex_11.Thm_ApproxDegradable_theorem_4_1
-- name    : ApproxDegradable.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:59.605498+00:00
-- url     : https://prove2.me/theorems/8c1167ba-cc44-530c-8dee-33fdb9ba5971
-- title:
--   Theorem 4.1: bounds on $Q_{ss}(\Phi)$ and $P_{ss}(\Phi)$ by $U_\Xi(\Phi)$ for $\varepsilon$-degradable channels
-- statement:
--   Let $\Phi:S(A)\to S(B)$ (Stinespring dilation with environment $E$) be $\varepsilon$-degradable with degrading channel $\Xi:S(B)\to S(E)$ (dilation $W$ with environment $F$), $\|\Phi^c-\Xi\circ\Phi\|_\diamond\le\varepsilon$. Then
--   (i) $Q_{ss}(\Phi)\le U_\Xi(\Phi)+\varepsilon\log|E|+\big(1+\frac\varepsilon2\big)h\big(\frac\varepsilon{2+\varepsilon}\big)$,
--   (ii) $P_{ss}(\Phi)\le U_\Xi(\Phi)+\varepsilon\big(2\log|E|+\frac12\log|F|\big)+\frac52\big(1+\frac\varepsilon2\big)h\big(\frac\varepsilon{2+\varepsilon}\big)$,
--   where $Q_{ss}(\Phi)=\sup_\Theta Q(\Phi\otimes\Theta)$ and $P_{ss}(\Phi)=\sup_\Theta P(\Phi\otimes\Theta)$ over symmetric channels $\Theta$ of any finite dimension (Eqs. (27)-(28)); in Lean, each bound is stated for every finite-dimensional symmetric $\Theta$. Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: U_Ξ(Φ) = max_ρ H(F|Ẽ)_ω with ω_{EẼF} = (W ⊗ 1)VρV†(W ⊗ 1)† (5) → UXi N Ξ = ⨆_ρ [H(ẼF) − H(Ẽ)] of ω_{ẼF} = stinespringState Ξ (N.apply ρ) = W Φ(ρ) W†, W the Kraus dilation of Ξ (environment F = Ξ.ι); reason: H(F|Ẽ) depends only on the marginal ω_{ẼF} = tr_E ω_{EẼF} = W Φ(ρ) W†
--   - reading: "choose Stinespring isometric dilations V and W" (p. 5); |F| the environment of W → every dilation V of Φ (|E| its environment) and the Kraus dilation W of Ξ (|F| = number of Kraus operators of Ξ, for any Kraus family of Ξ); reason: strongest reading: (ii) is claimed for whatever dilations were chosen; U_Ξ(Φ) does not depend on W
--   - encoding: Qss(Φ) ≤ c and Pss(Φ) ≤ c with Qss = sup_Θ Q(Φ ⊗ Θ), Pss = sup_Θ P(Φ ⊗ Θ) (27)-(28) → for every finite-dimensional symmetric channel Θ : QChannel c d, Q(Φ ⊗ Θ) ≤ c, resp. P(Φ ⊗ Θ) ≤ c, Φ ⊗ Θ the published tensorChannel; reason: a supremum is at most c iff every term is; this avoids a supremum over types
--   - reading: symmetric channels, "those with Θ = Θc" (p. 12, citing [35, 39]) → ZeroCapacityChannels.IsSymmetricChannel: a dilation U : A′ → B′ ⊗ B′ whose joint output–environment state UρU† is invariant under swapping the two factors; reason: this is the definition of symmetric channels in [35, 39], which the paper recalls, and the property its proof uses ("by the symmetry between B′ and E′", step (31)); it implies Θ = Θc
--   - encoding: ε ≥ 0 (implicit) → no hypothesis on ε beyond the diamond-norm hypothesis; reason: ε ≥ 0 follows from it; only h(ε/(2+ε)) occurs, with argument in [0, 1)
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Theorem 4.1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_df.hex_2f.Def_ApproxDegradable_UXi
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

open Classical in
/-- **Theorem 4.1**, arXiv:1412.0980v3, p. 13. If `Φ` (dilation with environment `E`) is
`ε`-degradable with degrading channel `Ξ` (dilation `W` with environment `F`,
`|F| = card Ξ.ι`), then for every finite-dimensional symmetric channel `Θ`
(i) `Q(Φ ⊗ Θ) ≤ U_Ξ(Φ) + ε log|E| + (1 + ε/2) h(ε/(2+ε))` and
(ii) `P(Φ ⊗ Θ) ≤ U_Ξ(Φ) + ε(2 log|E| + ½ log|F|) + (5/2)(1 + ε/2) h(ε/(2+ε))`,
i.e. the same bounds for `Qss(Φ) = sup_Θ Q(Φ ⊗ Θ)` and `Pss(Φ) = sup_Θ P(Φ ⊗ Θ)`
(Eqs. (27)-(28)). Logarithms base 2. -/
theorem theorem_4_1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel b N.ι) (ε : ℝ)
    (hdeg : diamondNorm (complChannel N) (compChannel Ξ N) ≤ ε) :
    (∀ {c d : Type} [Fintype c] [Fintype d] [DecidableEq c] [DecidableEq d]
        (S : QChannel c d), IsSymmetricChannel S →
        Q (tensorChannel N S) ≤ UXi N Ξ + ε * Real.logb 2 (Fintype.card N.ι : ℝ) +
          (1 + ε / 2) * binEnt (ε / (2 + ε))) ∧
    (∀ {c d : Type} [Fintype c] [Fintype d] [DecidableEq c] [DecidableEq d]
        (S : QChannel c d), IsSymmetricChannel S →
        P (tensorChannel N S) ≤ UXi N Ξ + ε * (2 * Real.logb 2 (Fintype.card N.ι : ℝ) +
          1 / 2 * Real.logb 2 (Fintype.card Ξ.ι : ℝ)) +
          5 / 2 * (1 + ε / 2) * binEnt (ε / (2 + ε))) := by sorry

end ApproxDegradable
