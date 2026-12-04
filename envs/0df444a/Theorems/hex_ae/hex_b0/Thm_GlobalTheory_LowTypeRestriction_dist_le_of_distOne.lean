-- Prove2me | Theorems.hex_ae.hex_b0.Thm_GlobalTheory_LowTypeRestriction_dist_le_of_distOne
-- name    : GlobalTheory.LowTypeRestriction.dist_le_of_distOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:25.464346+00:00
-- url     : https://prove2.me/theorems/aeb0bde7-1800-505b-b5c1-deedd29aa012
-- title:
--   Low Type Restriction: dist le of dist One
-- statement:
--   The Low Type Restriction construction uses the dist le of dist One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L38-L48

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec

theorem GlobalTheory.LowTypeRestriction.dist_le_of_distOne {n : ℕ} {x : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : distOne x ≤ δ ^ 2) :
    (x : Fin n → Fin n → ℂ) ∈ Metric.closedBall (α := Fin n → Fin n → ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) δ := by sorry
