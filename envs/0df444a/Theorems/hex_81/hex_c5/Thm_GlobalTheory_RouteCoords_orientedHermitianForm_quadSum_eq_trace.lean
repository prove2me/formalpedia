-- Prove2me | Theorems.hex_81.hex_c5.Thm_GlobalTheory_RouteCoords_orientedHermitianForm_quadSum_eq_trace
-- name    : GlobalTheory.RouteCoords.orientedHermitianForm_quadSum_eq_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:13.895745+00:00
-- url     : https://prove2.me/theorems/81c54a85-9c36-50ad-8159-6d3c5ab92a40
-- title:
--   Route Coords: oriented Hermitian Form quad Sum eq trace
-- statement:
--   The Route Coords construction uses the oriented Hermitian Form quad Sum eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L26-L34

import Mathlib
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
variable {A : Type} [CommRing A] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem GlobalTheory.RouteCoords.orientedHermitianForm_quadSum_eq_trace (c : A → A) (P : Matrix β β A) (Q : Matrix α α A) (x y : Matrix α β A) :
    ∑ a : β, ∑ b : β, ∑ k : α, ∑ d : α, P a b * c (y k b) * Q k d * x d a = (P * (y.map c)ᵀ * Q * x).trace := by sorry
