-- Prove2me | Theorems.hex_bb.hex_87.Thm_GlobalTheory_CompanionTheory_FinFlatModel_finite_of_model
-- name    : GlobalTheory.CompanionTheory.FinFlatModel.finite_of_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:18.589962+00:00
-- url     : https://prove2.me/theorems/bb87e24e-3818-4904-942b-e79245aa6f1f
-- title:
--   Fin Flat Model: finite of model
-- statement:
--   The Fin Flat Model construction uses the finite of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteSchemeMapFromSpecialFibre.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteSchemeMapFromSpecialFibre.lean#L118-L126

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSchemeMapFromSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFlatModel
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.FinFlatModel.finite_of_model {P : Type} [CommRing P] [Algebra R P]
    (X : Over (Spec (CommRingCat.of R))) [IsFinite X.hom] (i : X.left ≅ Spec (CommRingCat.of P))
    (hi : X.hom = i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R P))) :
    Module.Finite R P := by sorry
