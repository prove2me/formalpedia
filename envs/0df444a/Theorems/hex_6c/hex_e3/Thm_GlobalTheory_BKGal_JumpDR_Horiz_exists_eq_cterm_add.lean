-- Prove2me | Theorems.hex_6c.hex_e3.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_eq_cterm_add
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.exists_eq_cterm_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:56.873312+00:00
-- url     : https://prove2.me/theorems/6ce3cd38-a9d3-5847-86d6-47021483cea3
-- title:
--   Horiz: exists eq cterm add
-- statement:
--   The Horiz construction uses the exists eq cterm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L211-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L211-L217

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BKGal.JumpDR.Horiz.exists_eq_cterm_add (x : Ahat O K l e) :
    ∃ r : Ahat O K l e, x = AhatEq.equivAhat O K l e (C (cterm O K l e x)) + Ehat O K l e * r := by sorry
