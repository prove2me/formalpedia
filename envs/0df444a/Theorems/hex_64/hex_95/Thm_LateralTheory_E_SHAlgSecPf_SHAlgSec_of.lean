-- Prove2me | Theorems.hex_64.hex_95.Thm_LateralTheory_E_SHAlgSecPf_SHAlgSec_of
-- name    : LateralTheory.E.SHAlgSecPf.SHAlgSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:27.56717+00:00
-- url     : https://prove2.me/theorems/649553e0-cd3b-58ae-901f-c91422c049b1
-- title:
--   SHAlg Sec Pf: SHAlg Sec of
-- statement:
--   The SHAlg Sec Pf construction uses the SHAlg Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHAlgSecPf.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHAlgSecPf.lean#L35-L44

import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_2c.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_SHAlgSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.SHAlgSecPf

theorem LateralTheory.E.SHAlgSecPf.SHAlgSec_of : LateralTheory.E.SHSectionPf.SHAlgSec := by sorry
