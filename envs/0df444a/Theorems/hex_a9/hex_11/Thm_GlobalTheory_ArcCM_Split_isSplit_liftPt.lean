-- Prove2me | Theorems.hex_a9.hex_11.Thm_GlobalTheory_ArcCM_Split_isSplit_liftPt
-- name    : GlobalTheory.ArcCM.Split.isSplit_liftPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:30.696401+00:00
-- url     : https://prove2.me/theorems/a911b9f7-590d-5f8d-bf12-4e630d5ab477
-- title:
--   Split: is Split lift Pt
-- statement:
--   The Split construction uses the is Split lift Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsSplit.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsSplit.lean#L132-L141

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Split
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {n : ℕ}
variable (hc : ∀ y, D.c y ^ n = 1)
include hc

theorem GlobalTheory.ArcCM.Split.isSplit_liftPt : IsSplit D n (liftPt hc) := by sorry
