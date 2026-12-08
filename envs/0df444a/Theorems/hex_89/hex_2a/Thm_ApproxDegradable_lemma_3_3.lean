-- Prove2me | Theorems.hex_89.hex_2a.Thm_ApproxDegradable_lemma_3_3
-- name    : ApproxDegradable.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:41.88178+00:00
-- url     : https://prove2.me/theorems/892a3e01-8a38-5be2-854c-af3b9fbaa60b
-- title:
--   Lemma 3.3 (corrected: $\Xi_i:S(B_i)\to S(E_i)$): $U_{\Xi_1\otimes\Xi_2}(\Phi_1\otimes\Phi_2)=U_{\Xi_1}(\Phi_1)+U_{\Xi_2}(\Phi_2)$
-- statement:
--   Let $\Phi_i:S(A_i)\to S(B_i)$ ($i=1,2$) be channels with Stinespring dilations $V_i$ (environments $E_i$) and let $\Xi_i:S(B_i)\to S(E_i)$ be channels with dilations $W_i$. With $\Phi_1\otimes\Phi_2$ dilated by $V_1\otimes V_2$ and $\Xi_1\otimes\Xi_2$ by $W_1\otimes W_2$,
--   $$U_{\Xi_1\otimes\Xi_2}(\Phi_1\otimes\Phi_2)=U_{\Xi_1}(\Phi_1)+U_{\Xi_2}(\Phi_2).\qquad(6)$$
--
--   Differences from the source:
--   - correction: degrading channels Ξ1, Ξ2 : S(A) → S(E) → Ξi : S(Bi) → S(Ei); reason: typo: a degrading channel acts on the output of Φ (Definition 3.1, Eq. (5) with Ξ from B to Ẽ ≃ E, and the proof's state ω_{E1Ẽ1F1E2Ẽ2F2}); with domain S(A), U_Ξ(Φ) is not defined. Excludes no case
--   - generalization: Φ1, Φ2 : S(A) → S(B) (same spaces) and "degrading channels" Ξ1, Ξ2 → Φi : S(Ai) → S(Bi) with independent spaces, Ξi any channels S(Bi) → S(Ei) (no closeness to Φi^c); reason: U_Ξ(Φ) is defined for every channel Ξ : B → E and the proof uses no closeness; Ai = A, Bi = B is the printed special case
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: max over input states (Q⁽¹⁾, U_Ξ) and over finite ensembles (P⁽¹⁾) → real supremum ⨆ over density matrices, resp. over finite ensembles of any alphabet size; reason: the families are nonempty and bounded above (by log|B|, log|F|), and the maxima are attained, so sup = max
--   - encoding: U_Ξ(Φ) = max_ρ H(F|Ẽ)_ω with ω_{EẼF} = (W ⊗ 1)VρV†(W ⊗ 1)† (5) → UXi N Ξ = ⨆_ρ [H(ẼF) − H(Ẽ)] of ω_{ẼF} = stinespringState Ξ (N.apply ρ) = W Φ(ρ) W†, W the Kraus dilation of Ξ (environment F = Ξ.ι); reason: H(F|Ẽ) depends only on the marginal ω_{ẼF} = tr_E ω_{EẼF} = W Φ(ρ) W†
--   - reading: U for the product channels, dilations unspecified → Φ1 ⊗ Φ2 dilated by V1 ⊗ V2 (environment E1 × E2) and Ξ1 ⊗ Ξ2 by W1 ⊗ W2 (published tensorChannel); reason: the proof uses the product dilations (state ω_{E1Ẽ1F1E2Ẽ2F2})
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Lemma 3.3, p. 5 (PDF 5)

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

/-- **Lemma 3.3**, arXiv:1412.0980v3, p. 5 (additivity of `U`):
`U_{Ξ1⊗Ξ2}(Φ1 ⊗ Φ2) = U_{Ξ1}(Φ1) + U_{Ξ2}(Φ2)` for channels `Φi : S(Ai) → S(Bi)` (dilations `Vi`,
environments `Ei`) and degrading channels `Ξi : S(Bi) → S(Ei)` (dilations `Wi`); `Φ1 ⊗ Φ2` is
dilated by `V1 ⊗ V2` and `Ξ1 ⊗ Ξ2` by `W1 ⊗ W2`. -/
theorem lemma_3_3 {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [Fintype b₁] [Fintype a₂] [Fintype b₂]
    [DecidableEq a₁] [DecidableEq b₁] [DecidableEq a₂] [DecidableEq b₂]
    (N₁ : QChannel a₁ b₁) (N₂ : QChannel a₂ b₂) (Ξ₁ : QChannel b₁ N₁.ι) (Ξ₂ : QChannel b₂ N₂.ι) :
    UXi (tensorChannel N₁ N₂) (tensorChannel Ξ₁ Ξ₂) = UXi N₁ Ξ₁ + UXi N₂ Ξ₂ := by sorry

end ApproxDegradable
