-- Prove2me | Theorems.hex_ca.hex_31.Thm_GlobalTheory_LiftCoker_E_pow_mul_mem_colon_frob
-- name    : GlobalTheory.LiftCoker.E_pow_mul_mem_colon_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:15.213015+00:00
-- url     : https://prove2.me/theorems/ca31daa0-86c5-4bc9-87d0-1f3603ecd539
-- title:
--   Lift Coker: E pow mul mem colon frob
-- statement:
--   The Lift Coker construction uses the E pow mul mem colon frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinPowMulMemColonIdealFrobenius.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinPowMulMemColonIdealFrobenius.lean#L11-L52

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
open GlobalTheory GlobalTheory.LiftCoker

theorem GlobalTheory.LiftCoker.E_pow_mul_mem_colon_frob (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
    [TameDescentExponentData K l e a] (κ : Type) [Fintype κ] [DecidableEq κ] (η H : ℕ)
    (D₁ : BKDat O K l e a ι η H) (D₂ : BKDat O K l e a κ η H) (F : BKHom D₁ D₂) (τ : ZMod a) :
    ∀ α ∈ colon O K (F.mat τ),
      (X ^ e + (l : O⟦X⟧)) ^ (H + η) * α ∈ colon O K ((F.mat (τ - 1)).map (frob K l)) := by sorry
