-- Prove2me | Theorems.hex_77.hex_d1.Thm_GlobalTheory_ProjFlat_projRep_emb
-- name    : GlobalTheory.ProjFlat.projRep_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:34.465277+00:00
-- url     : https://prove2.me/theorems/77d1835a-fd75-5846-8076-4e6e15553e7d
-- title:
--   Proj Flat: proj Rep emb
-- statement:
--   The Proj Flat construction uses the proj Rep emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsProjCoordRepresentationHomogeneousIdealFla.lean#L206-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsProjCoordRepresentationHomogeneousIdealFla.lean#L206-L223

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} (e : σ ≃ Fin (n + 1)) (I : Ideal (MvPolynomial σ R))

theorem GlobalTheory.ProjFlat.projRep_emb (hI : ∀ F ∈ I, ∀ t, homogeneousComponent t F ∈ I) :
    ProjRep I (emb e I ≫ PSpace.str R n) ((O1 R n).pull (emb e I))
      (fun a => Cartier.secPull (coord R n (e a)) (emb e I)) := by sorry
