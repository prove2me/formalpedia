-- Prove2me | Theorems.hex_b1.hex_74.Thm_UpperTheory_quotient_moduli_object_exists
-- name    : UpperTheory.quotient_moduli_object_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:46:50.551352+00:00
-- url     : https://prove2.me/theorems/b174f5ba-3a16-5af1-ab59-bc6fa7555020
-- title:
--   Upper Theory: quotient moduli object exists
-- statement:
--   The Upper Theory construction uses the quotient moduli object exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/QuotientModuliObjectExists.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/QuotientModuliObjectExists.lean#L10-L18

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibre
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_69.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyIso
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliObjectExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen UpperTheory.Gal.Int.Geo

theorem UpperTheory.quotient_moduli_object_exists : UpperTheory.Gal.Int.Geo.QObj := by sorry
