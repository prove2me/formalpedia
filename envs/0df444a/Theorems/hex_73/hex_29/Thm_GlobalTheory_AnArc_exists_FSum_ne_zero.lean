-- Prove2me | Theorems.hex_73.hex_29.Thm_GlobalTheory_AnArc_exists_FSum_ne_zero
-- name    : GlobalTheory.AnArc.exists_FSum_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T10:58:19.717462+00:00
-- url     : https://prove2.me/theorems/73290811-3f04-40c9-9e10-5f9262cd91d7
-- title:
--   An Arc: exists FSum ne zero
-- statement:
--   The An Arc construction uses the exists FSum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FormalThetaSumShiftPeriodDiv.lean#L639-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FormalThetaSumShiftPeriodDiv.lean#L639-L642

import Mathlib
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)

theorem GlobalTheory.AnArc.exists_FSum_ne_zero (j : ℕ) [NeZero j] (α : A.X) {th : (Fin A.gB → ℂ) → ℂ} (h : th ≠ 0) :
    ∃ v, A.FSum j α th v ≠ 0 := by sorry
