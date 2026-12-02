-- Prove2me | Theorems.hex_b5.hex_92.Thm_LateralTheory_E_AbsorbPf_etaleAbsorbing_of_strongFilteredEtaleSystemExists
-- name    : LateralTheory.E.AbsorbPf.etaleAbsorbing_of_strongFilteredEtaleSystemExists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:54.292172+00:00
-- url     : https://prove2.me/theorems/b5929299-cee8-51a9-a9fa-a07115b8a9b2
-- title:
--   Absorb Pf: etale Absorbing of strong Filtered Etale System Exists
-- statement:
--   The Absorb Pf construction uses the etale Absorbing of strong Filtered Etale System Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AbsorbPf.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AbsorbPf.lean#L102-L102

import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.AbsorbPf

theorem LateralTheory.E.AbsorbPf.etaleAbsorbing_of_strongFilteredEtaleSystemExists (h2 : Sys2) : LateralTheory.E.ColimPf.Absorb := by sorry
