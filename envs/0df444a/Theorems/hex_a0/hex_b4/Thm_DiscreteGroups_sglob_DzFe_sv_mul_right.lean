-- Prove2me | Theorems.hex_a0.hex_b4.Thm_DiscreteGroups_sglob_DzFe_sv_mul_right
-- name    : DiscreteGroups.sglob.DzFe.sv_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:43.726146+00:00
-- url     : https://prove2.me/theorems/a0b4d4be-5be0-5b14-a199-ce03d1c72f1b
-- title:
--   Dz Fe: sv mul right
-- statement:
--   The Dz Fe construction uses the sv mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L34-L40

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.sv_mul_right (x : Mt g (m + 1)) (a : Gn g (m + 1)) (v : τ) :
    sv ψ₀ τ (x * (a : Mt g (m + 1))) v = sv ψ₀ τ x (τ.ρ a v) := by sorry
