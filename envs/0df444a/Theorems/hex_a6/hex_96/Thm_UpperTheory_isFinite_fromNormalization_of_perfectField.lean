-- Prove2me | Theorems.hex_a6.hex_96.Thm_UpperTheory_isFinite_fromNormalization_of_perfectField
-- name    : UpperTheory.isFinite_fromNormalization_of_perfectField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:33.112841+00:00
-- url     : https://prove2.me/theorems/a6969c86-dd22-5971-b2ed-ff37e5b2ff8f
-- title:
--   Upper Theory: is Finite from Normalization of perfect Field
-- statement:
--   The Upper Theory construction uses the is Finite from Normalization of perfect Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFiniteFromNormalizationOfPerfectField.lean#L8-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFiniteFromNormalizationOfPerfectField.lean#L8-L61

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_45.hex_45.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ModuleFiniteIntegralClosureOfFiniteTypePerfect
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_31.hex_dc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFiniteFromNormalizationOfPerfectField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4

theorem UpperTheory.isFinite_fromNormalization_of_perfectField :
    ∀ (k : Type) [Field k] [PerfectField k] {D T : Scheme.{0}} (t : T ⟶ Sp k) [LocallyOfFiniteType t] (f : D ⟶ T) [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f] [IsIntegral D], IsFinite f.fromNormalization := by sorry
