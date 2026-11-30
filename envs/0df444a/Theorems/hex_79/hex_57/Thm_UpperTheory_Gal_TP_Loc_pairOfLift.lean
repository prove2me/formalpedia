-- Prove2me | Theorems.hex_79.hex_57.Thm_UpperTheory_Gal_TP_Loc_pairOfLift
-- name    : UpperTheory.Gal.TP.Loc.pairOfLift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:18.069695+00:00
-- url     : https://prove2.me/theorems/7957d29d-897f-5b11-be1c-ec785e490938
-- title:
--   Loc: pair Of Lift
-- statement:
--   The Loc construction uses the pair Of Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/PairOfLift.lean#L36-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/PairOfLift.lean#L36-L123

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_3b.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Gal.TP.Loc.pairOfLift :
    UpperTheory.Gal.TP.Loc.LeftSmooth → UpperTheory.Gal.TP.Loc.KeepsSB → UpperTheory.Gal.TP.Loc.ModelDict → UpperTheory.Gal.TP.Loc.Separates → UpperTheory.Gal.TP.Loc.PairOfLift := by sorry
