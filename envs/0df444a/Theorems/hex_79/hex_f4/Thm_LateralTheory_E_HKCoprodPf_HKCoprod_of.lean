-- Prove2me | Theorems.hex_79.hex_f4.Thm_LateralTheory_E_HKCoprodPf_HKCoprod_of
-- name    : LateralTheory.E.HKCoprodPf.HKCoprod_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:05.003167+00:00
-- url     : https://prove2.me/theorems/79f41dd7-64f2-5c18-88e4-e889643b7c7c
-- title:
--   HKCoprod Pf: HKCoprod of
-- statement:
--   The HKCoprod Pf construction uses the HKCoprod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HKCoprodPf.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HKCoprodPf.lean#L81-L86

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_f3.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HKCoprodPf
set_option synthInstance.maxHeartbeats 400000

theorem LateralTheory.E.HKCoprodPf.HKCoprod_of : LateralTheory.E.CoprodPf.HKCoprod := by sorry
