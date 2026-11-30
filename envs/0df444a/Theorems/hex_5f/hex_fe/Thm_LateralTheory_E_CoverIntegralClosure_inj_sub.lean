-- Prove2me | Theorems.hex_5f.hex_fe.Thm_LateralTheory_E_CoverIntegralClosure_inj_sub
-- name    : LateralTheory.E.CoverIntegralClosure.inj_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:14.302243+00:00
-- url     : https://prove2.me/theorems/5ffe577f-995e-5408-a9ce-2d38a142bc44
-- title:
--   Cover Integral Closure: inj sub
-- statement:
--   The Cover Integral Closure construction uses the inj sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L8-L10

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

theorem LateralTheory.E.CoverIntegralClosure.inj_sub (P : Type) [CommRing P] [IsDomain P] :
    Function.Injective (algebraMap (integralClosure P (AlgebraicClosure (FractionRing P))) (AlgebraicClosure (FractionRing P))) := by sorry
