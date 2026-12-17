-- Prove2me | Theorems.hex_95.hex_b0.Thm_FullNonlocality_bell_functional_eq8
-- name    : FullNonlocality.bell_functional_eq8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.733463+00:00
-- url     : https://prove2.me/theorems/95b0c678-bb25-5854-bc7c-400b81f67ff3
-- title:
--   Bell functional (8) — $w_Q=w_{NS}=0$, $w_L\le-1$ for a fully nonlocal $p_Q$, and $I(p_Q)\le q\,w_L+(1-q)\,w_{NS}$
-- statement:
--   Let $p_Q$ be a behaviour of a finite Bell scenario and let $I$ be the functional with the coefficients (8): $I_{abxy}=-1$ if $p_Q(a,b|x,y)=0$ and $0$ otherwise. Then:
--
--   (i) $I(p)\le0$ for every behaviour $p$, and $I(p_Q)=0$; hence the largest quantum and non-signaling values are $w_Q=w_{NS}=0$ when $p_Q$ is quantum.
--
--   (ii) If $p_Q$ is fully nonlocal, then $I(p_L)\le-1$ for every local distribution $p_L$, i.e. $w_L\le-1$.
--
--   (iii) For every Bell functional $I$ and all reals $w_L,w_{NS}$ with $I(p)\le w_L$ for every local $p$ and $I(p)\le w_{NS}$ for every non-signaling behaviour $p$: if $p_Q=q\,p_L+(1-q)\,p_{NL}$ with $q\in[0,1]$, $p_L$ local and $p_{NL}$ a non-signaling behaviour, then $I(p_Q)\le q\,w_L+(1-q)\,w_{NS}$, and if moreover $q>0$ and $w_L<w_{NS}$ then $I(p_Q)<w_{NS}$. (So a nonzero local content rules out a Bell functional with $w_L<w_Q=w_{NS}$.)
--
--   Differences from the source:
--   - generalization: p_Q a quantum distribution → p_Q any behaviour; reason: the argument uses only p_Q ≥ 0 and the zero pattern; quantum distributions are behaviours
--   - reading: "a Bell functional with w_L < w_Q = w_NS cannot exist" when LC(p_Q) > 0, with w_L, w_NS the largest local and non-signaling values → (iii): the inequality I(p_Q) ≤ q w_L + (1 − q) w_NS and its strict consequence, for any upper bounds w_L, w_NS of I on the local and non-signaling sets; reason: the maxima are such upper bounds, so this specializes to the paper's w_L, w_NS; the paper's claim is the strict consequence (I(p_Q) = w_Q = w_NS is impossible)
--   - reading: w_Q = w_NS = 0 → (i): I(p) ≤ 0 for every behaviour and I(p_Q) = 0; reason: w_NS ≤ 0 since coefficients are ≤ 0 and p ≥ 0, and the value 0 is attained at p_Q itself
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Bell functional (8) (Sec. II B), p. 3

import Mathlib
import Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent
import Definitions.hex_c3.hex_d9.Def_FullNonlocality_BellFunctional

set_option autoImplicit false

open BellDetEff.TwoParty

namespace FullNonlocality

/-- The Bell functional (8) (arXiv:2604.26605v1, Sec. II B, p. 3). Let `pQ` be a behaviour and
`I_{abxy} = −1` where `pQ(a, b|x, y) = 0`, `0` elsewhere.
(i) `I(p) ≤ 0` for every behaviour `p` and `I(pQ) = 0` (so `w_Q = w_NS = 0`);
(ii) if `pQ` is fully nonlocal, `I(pL) ≤ −1` for every local distribution `pL` (`w_L ≤ −1`);
(iii) for every Bell functional `I` with `I(p) ≤ w_L` on local and `I(p) ≤ w_NS` on non-signaling
behaviours, a decomposition `pQ = q pL + (1 − q) pNL` (`pL` local, `pNL` non-signaling) gives
`I(pQ) ≤ q w_L + (1 − q) w_NS`, which is `< w_NS` when `q > 0` and `w_L < w_NS`. -/
theorem bell_functional_eq8 {n n' mA mB : ℕ} (pQ : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (hpQ : IsBehaviour pQ) :
    ((∀ p : Fin mA → Fin mB → Fin n → Fin n' → ℝ, IsBehaviour p →
        bellValue (zeroPatternCoeffs pQ) p ≤ 0) ∧
      bellValue (zeroPatternCoeffs pQ) pQ = 0) ∧
    (IsFullyNonlocal pQ → ∀ pL : Fin mA → Fin mB → Fin n → Fin n' → ℝ, IsLocal pL →
        bellValue (zeroPatternCoeffs pQ) pL ≤ -1) ∧
    (∀ (I : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (wL wNS q : ℝ)
        (pL pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ),
        (∀ p, IsLocal p → bellValue I p ≤ wL) →
        (∀ p, IsBehaviour p → NoSignaling p → bellValue I p ≤ wNS) →
        0 ≤ q → q ≤ 1 → IsLocal pL → IsBehaviour pNL → NoSignaling pNL →
        (∀ a b x y, pQ a b x y = q * pL a b x y + (1 - q) * pNL a b x y) →
        bellValue I pQ ≤ q * wL + (1 - q) * wNS ∧
          (0 < q → wL < wNS → bellValue I pQ < wNS)) := by sorry

end FullNonlocality
