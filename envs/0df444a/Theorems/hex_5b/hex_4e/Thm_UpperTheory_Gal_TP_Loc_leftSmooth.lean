-- Prove2me | Theorems.hex_5b.hex_4e.Thm_UpperTheory_Gal_TP_Loc_leftSmooth
-- name    : UpperTheory.Gal.TP.Loc.leftSmooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:17.239971+00:00
-- url     : https://prove2.me/theorems/5b4e8f93-0a1c-53ee-ab91-2e738273d563
-- title:
--   Loc: left Smooth
-- statement:
--   The Loc construction uses the left Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/LeftSmooth.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/LeftSmooth.lean#L7-L37

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_50.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_LeftSmooth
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

theorem UpperTheory.Gal.TP.Loc.leftSmooth :
    UpperTheory.Gal.TP.Loc.LeftSmooth := by sorry
