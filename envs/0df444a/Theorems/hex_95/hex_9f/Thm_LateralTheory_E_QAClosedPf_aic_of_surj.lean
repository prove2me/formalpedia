-- Prove2me | Theorems.hex_95.hex_9f.Thm_LateralTheory_E_QAClosedPf_aic_of_surj
-- name    : LateralTheory.E.QAClosedPf.aic_of_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:33.669923+00:00
-- url     : https://prove2.me/theorems/959fb41c-4672-5ad0-9d9b-3af4cd237596
-- title:
--   QAClosed Pf: aic of surj
-- statement:
--   The QAClosed Pf construction uses the aic of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QAClosedPf.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QAClosedPf.lean#L10-L17

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_e9.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_QAClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.QAClosedPf
open LateralTheory.E.t_E1Cut

theorem LateralTheory.E.QAClosedPf.aic_of_surj {T S : Type} [CommRing T] [CommRing S] (π : T →+* S) (hT : AIC T)
    (hπ : Function.Surjective π) : AIC S := by sorry
