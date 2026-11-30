-- Prove2me | Theorems.hex_81.hex_c4.Thm_PositivityTheory_Rg_BcB_CV_QuotientIntegral_enorm_ofReal_toReal_le
-- name    : PositivityTheory.Rg.BcB.CV.QuotientIntegral.enorm_ofReal_toReal_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:26.454129+00:00
-- url     : https://prove2.me/theorems/81c4b181-1971-5311-826c-c1ae58988b65
-- title:
--   Quotient Integral: enorm of Real to Real le
-- statement:
--   The Quotient Integral construction uses the enorm of Real to Real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/LintegralIndicatorNeTop.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/LintegralIndicatorNeTop.lean#L12-L14

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_37.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_LintegralIndicatorNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
open PositivityTheory.Rg.BcB.CV.QuotientIntegral

theorem PositivityTheory.Rg.BcB.CV.QuotientIntegral.enorm_ofReal_toReal_le (r : ℝ≥0∞) : ‖((r.toReal : ℝ) : ℂ)‖ₑ ≤ r := by sorry
