-- Prove2me | Theorems.hex_c3.hex_a1.Thm_GlobalTheory_HoweR_LiftMod_kstable_of_units
-- name    : GlobalTheory.HoweR.LiftMod.kstable_of_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:10.449257+00:00
-- url     : https://prove2.me/theorems/c3a134a2-9379-59e2-bb42-c701f0d95254
-- title:
--   Lift Mod: kstable of units
-- statement:
--   The Lift Mod construction uses the kstable of units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHighestWeightLiftModStableSubspace.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHighestWeightLiftModStableSubspace.lean#L9-L28

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_6c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspace
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.LiftMod

theorem GlobalTheory.HoweR.LiftMod.kstable_of_units {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (U : Submodule ℂ V) (h : ∀ a b : Ix p q, a.isLeft = b.isLeft → ∀ u ∈ U, units act a b u ∈ U) : KStable act U := by sorry
