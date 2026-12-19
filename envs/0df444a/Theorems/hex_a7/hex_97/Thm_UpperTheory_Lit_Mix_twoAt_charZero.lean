-- Prove2me | Theorems.hex_a7.hex_97.Thm_UpperTheory_Lit_Mix_twoAt_charZero
-- name    : UpperTheory.Lit.Mix.twoAt_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:41:37.9453+00:00
-- url     : https://prove2.me/theorems/a7971f1d-8487-5733-8e83-9b8548f129c3
-- title:
--   Mix: two At char Zero
-- statement:
--   The Mix construction uses the two At char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TwoAtCharZero.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TwoAtCharZero.lean#L9-L11

import Mathlib
import Definitions.hex_22.hex_75.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MultiAt
import Definitions.hex_2d.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ThmBChar0
import Definitions.hex_2c.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TwoAtCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL NumberField IsDedekindDomain
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Mix

theorem UpperTheory.Lit.Mix.twoAt_charZero (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] :
    TwoAt k := by sorry
