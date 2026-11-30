-- Prove2me | Theorems.hex_5b.hex_57.Thm_UpperTheory_exists_root_of_kummer_class_eq_zero
-- name    : UpperTheory.exists_root_of_kummer_class_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T00:14:40.501376+00:00
-- url     : https://prove2.me/theorems/5b571733-8fdd-5b45-8025-1b783983415d
-- title:
--   Upper Theory: exists root of kummer class eq zero
-- statement:
--   The Upper Theory construction uses the exists root of kummer class eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsRootOfKummerClassEqZero.lean#L126-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsRootOfKummerClassEqZero.lean#L126-L178

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KumSExact
import Definitions.hex_65.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EqOfUnitGlobalSectionEq
import Definitions.hex_bc.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerClassAddOfUnitSecAdd
import Definitions.hex_78.hex_ce.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUnitEqMultiplicativeGroupSection
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_a6.hex_11.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootOfKummerClassEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open UpperTheory.KumRoot

theorem UpperTheory.exists_root_of_kummer_class_eq_zero :
    ∀ (q : ℕ) [NeZero q] (X : Scheme.{0}) (w : (Γ(X, ⊤))ˣ), IsUnit (q : Γ(X, ⊤)) → kum q w = 0 → ∃ v : (Γ(X, ⊤))ˣ, v ^ q = w := by sorry
