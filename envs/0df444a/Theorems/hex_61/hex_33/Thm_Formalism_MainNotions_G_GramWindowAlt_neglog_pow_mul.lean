-- Prove2me | Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_G_GramWindowAlt_neglog_pow_mul
-- name    : Formalism.MainNotions.G.GramWindowAlt.neglog_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:28.513021+00:00
-- url     : https://prove2.me/theorems/613345de-71ae-5ce5-956d-eefe4c2cfacc
-- title:
--   Gram Window Alt: neglog pow mul
-- statement:
--   The Gram Window Alt construction uses the neglog pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NeglogPowMul.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NeglogPowMul.lean#L14-L21

import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
import Definitions.hex_40.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NeglogPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ} (w e : Fin r → σ)

theorem Formalism.MainNotions.G.GramWindowAlt.neglog_pow_mul (x0 : ℕ) (c : ℚ_[p]) (hc : c ≠ 0) :
    -Real.logb p ‖(p : ℚ_[p]) ^ x0 * c‖ = (x0 : ℝ) + c.valuation := by sorry
