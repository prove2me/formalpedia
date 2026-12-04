-- Prove2me | Theorems.hex_7a.hex_16.Thm_GlobalTheory_FibreAmple_relAmple_of_geometricFibres
-- name    : GlobalTheory.FibreAmple.relAmple_of_geometricFibres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:13:14.284619+00:00
-- url     : https://prove2.me/theorems/7a1626ab-9679-58df-a95e-ea5606ccdd22
-- title:
--   Fibre Ample: rel Ample of geometric Fibres
-- statement:
--   The Fibre Ample construction uses the rel Ample of geometric Fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RelAmpleOfAmpleGeometricFibresAbelianScheme.lean#L78-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RelAmpleOfAmpleGeometricFibresAbelianScheme.lean#L78-L107

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_2f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjectiveStatement
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.FibreAmple
variable {S X T₁ T₂ X₁ X₂ : Scheme.{0}} {f : X ⟶ S} {M : LB X} {π₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ T₁} {t₁ : T₁ ⟶ S}
  {π₂ : X₂ ⟶ X} {f₂ : X₂ ⟶ T₂} {t₂ : T₂ ⟶ S}

theorem GlobalTheory.FibreAmple.relAmple_of_geometricFibres : Out.Laws → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Sp K ⟶ S), Out.RelAmple (Over.mk (pullback.snd P.A.hom y)) (M.pull (pullback.fst P.A.hom y))) → Out.RelAmple P.A M := by sorry
