-- Prove2me | Theorems.hex_a8.hex_17.Thm_GroundTheory_Global_isGalois_isCyclic_of_finrank_eq_two
-- name    : GroundTheory.Global.isGalois_isCyclic_of_finrank_eq_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.24204+00:00
-- url     : https://prove2.me/theorems/a817bcd8-c900-540c-893d-91c7f3afee31
-- title:
--   Global: is Galois is Cyclic of finrank eq two
-- statement:
--   The Global construction uses the is Galois is Cyclic of finrank eq two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L86-L89

import Mathlib
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module IsDedekindDomain AdeleBaseChange
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.isGalois_isCyclic_of_finrank_eq_two (h : finrank K L = 2) :
    IsGalois K L ∧ IsCyclic Gal(L/K) := by sorry
