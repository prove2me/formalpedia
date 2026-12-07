-- Prove2me | Theorems.hex_a0.hex_e2.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_Ehat_eq
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.exists_Ehat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:56.152485+00:00
-- url     : https://prove2.me/theorems/a0e2a4f7-807d-57bd-a088-1c4aea2cd302
-- title:
--   Horiz: exists Ehat eq
-- statement:
--   The Horiz construction uses the exists Ehat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L46-L53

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
variable (O K l e)

theorem GlobalTheory.BKGal.JumpDR.Horiz.exists_Ehat_eq : ∃ w : (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧,
    AhatEq.equivAhat O K l e X = Ehat O K l e * AhatEq.equivAhat O K l e w := by sorry
