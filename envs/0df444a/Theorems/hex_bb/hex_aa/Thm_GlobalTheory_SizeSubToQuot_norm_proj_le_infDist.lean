-- Prove2me | Theorems.hex_bb.hex_aa.Thm_GlobalTheory_SizeSubToQuot_norm_proj_le_infDist
-- name    : GlobalTheory.SizeSubToQuot.norm_proj_le_infDist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:43.051653+00:00
-- url     : https://prove2.me/theorems/bbaa8a55-fbf2-5b63-bafd-bc1fa3e6d09c
-- title:
--   Size Sub To Quot: norm proj le inf Dist
-- statement:
--   The Size Sub To Quot construction uses the norm proj le inf Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFramesSubspace.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFramesSubspace.lean#L12-L19

import Mathlib
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Matrix NumberField Finset GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
noncomputable section
open GlobalTheory GlobalTheory.SizeSubToQuot

theorem GlobalTheory.SizeSubToQuot.norm_proj_le_infDist {ι : Type} [Fintype ι] (P Q : Submodule ℂ (EuclideanSpace ℂ ι)) (h : Q ≤ P)
    (x : EuclideanSpace ℂ ι) :
    ‖Pᗮ.starProjection x‖ ≤ Metric.infDist x (Q : Set (EuclideanSpace ℂ ι)) := by sorry
