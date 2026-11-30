-- Prove2me | Theorems.hex_a9.hex_b6.Thm_UpperTheory_equiv_of_affine_bijective
-- name    : UpperTheory.equiv_of_affine_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:27:06.648576+00:00
-- url     : https://prove2.me/theorems/a9b607fb-99a2-5f23-9a0d-cf615e5a59b3
-- title:
--   Upper Theory: equiv of affine bijective
-- statement:
--   The Upper Theory construction uses the equiv of affine bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EquivOfAffineBijective.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EquivOfAffineBijective.lean#L32-L52

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIsoStatement
import Definitions.hex_f9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIsoStatement
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfAffineBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open CochainComplex CochainComplex.HomComplex
open UpperTheory.EquivOfAffineBijective₂

theorem UpperTheory.equiv_of_affine_bijective :
    ∀ (R : Type) [CommRing R] (F : Shv R) {P Q : PSh} (f : P ⟶ Q), (∀ T : Scheme.{0}, IsAffine T → Function.Bijective (f.app (op T))) → Eqv R (disc.map f) F := by sorry
