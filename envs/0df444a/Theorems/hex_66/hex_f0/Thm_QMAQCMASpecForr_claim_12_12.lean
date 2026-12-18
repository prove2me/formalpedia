-- Prove2me | Theorems.hex_66.hex_f0.Thm_QMAQCMASpecForr_claim_12_12
-- name    : QMAQCMASpecForr.claim_12_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:35.614484+00:00
-- url     : https://prove2.me/theorems/66f0db32-b7eb-5856-98f7-da73b4a1f54b
-- title:
--   Claim 12.12 (proof of Lemma 12.11) (p. 66): ∏ e_{x_i}(W_i) is ε/2-close to ∏ p_{x_i}(exp(−κW_i/2))
-- statement:
--   For $T\ge1$, $\varepsilon\in(0,1)$, pairwise commuting $W_1,\dots,W_T\succeq0$ satisfying (125a)-(125b) with $M>0$, and $\mathbf x\in\{0,1\}^T$: $\big\|\prod_{i=1}^Te_{x_i}(W_i)-\prod_{i=1}^Tp_{x_i}(\exp(-\kappa W_i/2))\big\|_{op}\le\varepsilon/2$ (154), with $p_0,p_1$ of (153), $\kappa=1/10$ and $\mathrm{TSqrt}$ summed to $\lceil d''\rceil$, $d''=4+\frac32(\ln T+\ln(1/\varepsilon))$.
--
--   Differences from the source:
--   - reading: TSqrt summed to d'' = 4 + (3/2)(ln T + ln(1/eps)) → summed to ceil(d''); reason: d'' is not an integer; rounding up keeps (156e)
--   - reading: Claim 12.12 inside the proof of Lemma 12.11 → the lemma's hypotheses (T >= 1, eps in (0,1), pairwise commuting PSD W_i with (125a)-(125b)) as binders; reason: the claim is stated in the proof
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
-- source:
--   arXiv:2511.09551v2, Claim 12.12 (proof of Lemma 12.11), p. 66

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 12.12** (proof of Lemma 12.11; arXiv:2511.09551v2, p. 66). For pairwise commuting
`W₁, …, W_T ⪰ 0` satisfying (125a)–(125b), `ε ∈ (0, 1)` and `𝐱 ∈ {0,1}^T`,
`‖∏_{i=1}^T e_{x_i}(W_i) − ∏_{i=1}^T p_{x_i}(exp(−κW_i/2))‖_op ≤ ε/2` (154), with `p₀, p₁` of
(153) and `TSqrt` summed to `⌈d″⌉`, `d″ = 4 + (3/2)(ln T + ln(1/ε))`. -/
theorem claim_12_12 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (T : ℕ) (hT : 1 ≤ T) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (M : ℝ) (hM : 0 < M) (W : Fin T → Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (hpsd : ∀ i, (W i).PosSemidef) (hcomm : ∀ i j, Commute (W i) (W j))
    (hW : ∀ i, Pred127 M (W i)) (x : Fin T → Bool) :
    opNorm (oprod (fun i => eOp (x i) (W i)) -
      oprod (fun i => polyOp (pPoly (dpp T ε) (x i)) (expHalf (W i)))) ≤ ε / 2 := by sorry

end QMAQCMASpecForr
