-- Prove2me | Theorems.hex_8b.hex_9c.Thm_GlobalTheory_LeviProj_keeps_orth
-- name    : GlobalTheory.LeviProj.keeps_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:14.65043+00:00
-- url     : https://prove2.me/theorems/8b9cc712-24ac-5453-9afb-884cb888c9d4
-- title:
--   Levi Proj: keeps orth
-- statement:
--   The Levi Proj construction uses the keeps orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProjectionToLevi.lean#L70-L75

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LeviProj
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.LeviProj.keeps_orth {p : UJ ε} {U : Submodule ℂ (Fin n → ℂ)} (hp : ∀ y ∈ U, uMat p *ᵥ y ∈ U) {y : Fin n → ℂ}
    (hy : ∀ z ∈ U, star z ⬝ᵥ (Jm ε *ᵥ y) = 0) : ∀ z ∈ U, star z ⬝ᵥ (Jm ε *ᵥ (uMat p⁻¹ *ᵥ y)) = 0 := by sorry
