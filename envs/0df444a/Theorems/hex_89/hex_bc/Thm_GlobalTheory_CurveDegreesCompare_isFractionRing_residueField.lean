-- Prove2me | Theorems.hex_89.hex_bc.Thm_GlobalTheory_CurveDegreesCompare_isFractionRing_residueField
-- name    : GlobalTheory.CurveDegreesCompare.isFractionRing_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:31:12.721773+00:00
-- url     : https://prove2.me/theorems/89bc5fd8-86b2-5b13-9a15-cb3b1f24ca26
-- title:
--   Curve Degrees Compare: is Fraction Ring residue Field
-- statement:
--   The Curve Degrees Compare construction uses the is Fraction Ring residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeOfIsOpenImmersion.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeOfIsOpenImmersion.lean#L49-L61

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CurveDegreesCompare

theorem GlobalTheory.CurveDegreesCompare.isFractionRing_residueField (X : Scheme.{0}) [IsIntegral X] [IsAffine X] {x : X}
    (hx : x = genericPoint X) :
    letI := (X.Γevaluation x).hom.toAlgebra
    IsFractionRing Γ(X, ⊤) (X.residueField x) := by sorry
