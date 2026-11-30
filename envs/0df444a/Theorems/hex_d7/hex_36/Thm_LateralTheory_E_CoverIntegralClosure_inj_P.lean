-- Prove2me | Theorems.hex_d7.hex_36.Thm_LateralTheory_E_CoverIntegralClosure_inj_P
-- name    : LateralTheory.E.CoverIntegralClosure.inj_P
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:15.219295+00:00
-- url     : https://prove2.me/theorems/d7364c10-98d9-5fa0-a510-3110a71ad5da
-- title:
--   Cover Integral Closure: inj P
-- statement:
--   The Cover Integral Closure construction uses the inj P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L32-L39

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_CoverIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CoverIntegralClosure

theorem LateralTheory.E.CoverIntegralClosure.inj_P (P : Type) [CommRing P] [IsDomain P] :
    Function.Injective (algebraMap P (integralClosure P (AlgebraicClosure (FractionRing P)))) := by sorry
