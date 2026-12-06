-- Prove2me | Theorems.hex_6a.hex_8a.Thm_GlobalTheory_SerLetters_coord_mem_fieldRange
-- name    : GlobalTheory.SerLetters.coord_mem_fieldRange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:13:20.4874+00:00
-- url     : https://prove2.me/theorems/6a8ac64b-cdd9-5070-b41f-9936f91e5b4f
-- title:
--   Ser Letters: coord mem field Range
-- statement:
--   The Ser Letters construction uses the coord mem field Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmVecEqPhaseLetters.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmVecEqPhaseLetters.lean#L14-L44

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRatConstMul
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowestWeightVectorsAtRows
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_35.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmVecEqPhaseLetters
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.SerLetters

theorem GlobalTheory.SerLetters.coord_mem_fieldRange {ι K J : Type} [Field K] [Fintype J] (σ : K →+* ℂ) (e : J → MvPolynomial ι K)
    (hli : LinearIndependent ℂ fun j => MvPolynomial.map σ (e j)) (a : J → ℂ)
    (hx : ∀ m, MvPolynomial.coeff m (∑ j, a j • MvPolynomial.map σ (e j)) ∈ σ.fieldRange) (j : J) :
    a j ∈ σ.fieldRange := by sorry
