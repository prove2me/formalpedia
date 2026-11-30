-- Prove2me | Theorems.hex_6b.hex_55.Thm_GlobalTheory_Sieg_sg_smul
-- name    : GlobalTheory.Sieg.sg_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:03:15.222101+00:00
-- url     : https://prove2.me/theorems/6b55caa4-4943-4a32-aded-3f9eab299c10
-- title:
--   Sieg: sg smul
-- statement:
--   The Sieg construction uses the sg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionTransformation.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionTransformation.lean#L13-L16

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularSSmulStatement
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmulStatement
import Definitions.hex_57.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2ActionStatement
import Definitions.hex_a1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularLawOfSAndTStatement
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg

theorem GlobalTheory.Sieg.sg_smul (c : ℕ) (x : Fin 2 → ℚ) (γ : SL(2, ℤ)) (τ : ℍ) (hx : admitted c x) :
    sg c x (γ • τ) = sg c (act x γ) τ := by sorry
