-- Prove2me | Theorems.hex_82.hex_25.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_pull
-- name    : LateralTheory.EtaleFoundations.LocBasicPf.loc_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:45.203888+00:00
-- url     : https://prove2.me/theorems/8225a8d5-f0fa-5a13-9bca-7f9edee1b055
-- title:
--   Loc Basic Pf: loc pull
-- statement:
--   The Loc Basic Pf construction uses the loc pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocalPropertyBasicClosureProperties.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocalPropertyBasicClosureProperties.lean#L24-L28

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.LocBasicPf

theorem LateralTheory.EtaleFoundations.LocBasicPf.loc_pull (U W : Scheme.{0}) (k : W ⟶ U) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (hP : Loc U P) : Loc W fun V g => P V (g ≫ k) := by sorry
