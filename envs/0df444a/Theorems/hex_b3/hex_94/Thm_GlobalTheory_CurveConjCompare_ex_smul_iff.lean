-- Prove2me | Theorems.hex_b3.hex_94.Thm_GlobalTheory_CurveConjCompare_ex_smul_iff
-- name    : GlobalTheory.CurveConjCompare.ex_smul_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:00:21.515439+00:00
-- url     : https://prove2.me/theorems/b3945eae-dee7-5426-9b0e-38aa08ad75fa
-- title:
--   Curve Conj Compare: ex smul iff
-- statement:
--   The Curve Conj Compare construction uses the ex smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FixesRootOfActsTorsion.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FixesRootOfActsTorsion.lean#L65-L80

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FieldFixesCurve
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CmHostRootComplexEqPmSqrt
import Definitions.hex_e7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugation
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_32.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmActionPolarisedCurveAdjointConj
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_3b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FixesRootOfActsTorsion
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat GlobalTheory.IndefiniteRowSideFullHecke
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CurveConjCompare
open CurveEndo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CurveConjCompare.ex_smul_iff (C : Curve H) (W : C.P.A ⟶ C.P.A) (α : ℂ) :
    (∀ z, C.u.ex (α • z) = C.u.ex z ≫ W) ↔ ∀ z, C.pt z ≫ W.left = C.pt (α * z) := by sorry
