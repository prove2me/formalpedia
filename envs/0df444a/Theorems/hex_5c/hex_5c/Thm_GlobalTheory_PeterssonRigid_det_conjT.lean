-- Prove2me | Theorems.hex_5c.hex_5c.Thm_GlobalTheory_PeterssonRigid_det_conjT
-- name    : GlobalTheory.PeterssonRigid.det_conjT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:47.419267+00:00
-- url     : https://prove2.me/theorems/5c5c1e7c-ce6d-40aa-96fa-909e79f981f0
-- title:
--   Petersson Rigid: det conj T
-- statement:
--   The Petersson Rigid construction uses the det conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L18-L22

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid

theorem GlobalTheory.PeterssonRigid.det_conjT {r : ℕ} {M x : Matrix (Fin r) (Fin r) ℂ} (hM : M.det ≠ 0) (hx : x.det ≠ 0) :
    (xᵀ * M * x.map (starRingEnd ℂ)).det ≠ 0 := by sorry
