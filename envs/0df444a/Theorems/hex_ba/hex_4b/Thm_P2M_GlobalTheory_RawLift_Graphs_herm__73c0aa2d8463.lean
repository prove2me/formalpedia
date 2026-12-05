-- Prove2me | Theorems.hex_ba.hex_4b.Thm_P2M_GlobalTheory_RawLift_Graphs_herm__73c0aa2d8463
-- name    : P2M_GlobalTheory_RawLift_Graphs_herm__73c0aa2d8463
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:40.043741+00:00
-- url     : https://prove2.me/theorems/ba4be992-d22b-54bd-ba85-f325df5366f6
-- title:
--   P2 M Global Theory Raw Lift Graphs herm  73c0aa2d8463: P2 M Global Theory Raw Lift Graphs herm  73c0aa2d8463
-- statement:
--   The P2 M Global Theory Raw Lift Graphs herm  73c0aa2d8463 construction uses the P2 M Global Theory Raw Lift Graphs herm  73c0aa2d8463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangiansTransverseEqGraphsRationalUnitary.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangiansTransverseEqGraphsRationalUnitary.lean#L65-L68

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangiansTransverseEqGraphsRationalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Graphs
variable {D : D7}

theorem P2M_GlobalTheory_RawLift_Graphs_herm__73c0aa2d8463 (W : HSp D) : W.gramᵀ.map (starRingAut : D.host.E ≃+* D.host.E) = W.gram := by sorry

alias «GlobalTheory».«RawLift».«Graphs».«herm'» := P2M_GlobalTheory_RawLift_Graphs_herm__73c0aa2d8463
