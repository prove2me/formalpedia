-- Prove2me | Theorems.hex_66.hex_c8.Thm_GlobalTheory_RouteCoords_submatrix_mul_blk_inr
-- name    : GlobalTheory.RouteCoords.submatrix_mul_blk_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:58.148952+00:00
-- url     : https://prove2.me/theorems/66c88918-a56c-5a97-8e44-dd04ca751383
-- title:
--   Route Coords: submatrix mul blk inr
-- statement:
--   The Route Coords construction uses the submatrix mul blk inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L72-L78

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

theorem GlobalTheory.RouteCoords.submatrix_mul_blk_inr (e : Fin p ⊕ Fin q ≃ Fin d) (x : Matrix (Fin n) (Fin d) R)
    (P : Matrix (Fin p) (Fin p) R) (Q : Matrix (Fin q) (Fin q) R) :
    (x * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P Q).submatrix id (fun k => e (.inr k)) = x.submatrix id (fun k => e (.inr k)) * Q := by sorry
