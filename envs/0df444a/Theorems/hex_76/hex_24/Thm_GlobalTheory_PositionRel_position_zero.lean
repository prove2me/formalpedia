-- Prove2me | Theorems.hex_76.hex_24.Thm_GlobalTheory_PositionRel_position_zero
-- name    : GlobalTheory.PositionRel.position_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:05.820612+00:00
-- url     : https://prove2.me/theorems/76249f6d-aa39-54f2-bee6-9cb0729afed8
-- title:
--   Position Rel: position zero
-- statement:
--   The Position Rel construction uses the position zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L173-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L173-L196

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)

theorem GlobalTheory.PositionRel.position_zero (hlie : IsLieAct act) (hN : KStable act N) (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N)
    (hΨ : ∀ g, phiN act N 1 (section1 Ψ 0 g) = 0) : phiN act N (k + 1) Ψ ∈ filt act N k := by sorry
