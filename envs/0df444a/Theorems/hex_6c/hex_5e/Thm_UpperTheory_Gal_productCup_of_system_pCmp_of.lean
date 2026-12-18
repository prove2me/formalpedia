-- Prove2me | Theorems.hex_6c.hex_5e.Thm_UpperTheory_Gal_productCup_of_system_pCmp_of
-- name    : UpperTheory.Gal.productCup_of_system.pCmp_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:46:08.914765+00:00
-- url     : https://prove2.me/theorems/6c5e3e8b-177d-5483-ba4c-33f3a935d60d
-- title:
--   product Cup of system: p Cmp of
-- statement:
--   The product Cup of system construction uses the p Cmp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CubeDifferentialIdentityApply.lean#L172-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CubeDifferentialIdentityApply.lean#L172-L222

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_64.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdBasic
import Definitions.hex_4f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeDifferentialIdentityApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.pCmp_of :
    PLift → ColP → CechKoszulSystemBoundaryCriterion → SysBasic → SysOk → KoszulBoundaryOfComponentMemIdeal → KSub → RS → GoodZ → ThMuLat → MuSpan → ActsLin → WdUni → PCmp := by sorry
