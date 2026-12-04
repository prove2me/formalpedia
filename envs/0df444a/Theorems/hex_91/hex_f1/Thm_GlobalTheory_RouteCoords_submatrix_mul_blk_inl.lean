-- Prove2me | Theorems.hex_91.hex_f1.Thm_GlobalTheory_RouteCoords_submatrix_mul_blk_inl
-- name    : GlobalTheory.RouteCoords.submatrix_mul_blk_inl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:00.405564+00:00
-- url     : https://prove2.me/theorems/91f1502c-8c87-5f32-9ef7-e9f129b5a0c5
-- title:
--   Route Coords: submatrix mul blk inl
-- statement:
--   The Route Coords construction uses the submatrix mul blk inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L64-L70

import Mathlib
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.WeilM
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.RouteCoords
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
variable {R : Type} [CommRing R] {n p q d : ℕ}

theorem GlobalTheory.RouteCoords.submatrix_mul_blk_inl (e : Fin p ⊕ Fin q ≃ Fin d) (x : Matrix (Fin n) (Fin d) R)
    (P : Matrix (Fin p) (Fin p) R) (Q : Matrix (Fin q) (Fin q) R) :
    (x * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P Q).submatrix id (fun k => e (.inl k)) = x.submatrix id (fun k => e (.inl k)) * P := by sorry
