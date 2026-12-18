-- Prove2me | Theorems.hex_98.hex_0d.Thm_UpperTheory_Gal_productCup_of_system_colP_of
-- name    : UpperTheory.Gal.productCup_of_system.colP_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:54:00.139482+00:00
-- url     : https://prove2.me/theorems/980df6ee-ec5e-5551-a6cb-e8cad9e94e78
-- title:
--   product Cup of system: col P of
-- statement:
--   The product Cup of system construction uses the col P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulActionInclusion.lean#L187-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulActionInclusion.lean#L187-L225

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_af.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulActionInclusion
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

theorem UpperTheory.Gal.productCup_of_system.colP_of :
    RegLat → LatOm → LatA → K1 → LocD → GoodZ → ColP := by sorry
