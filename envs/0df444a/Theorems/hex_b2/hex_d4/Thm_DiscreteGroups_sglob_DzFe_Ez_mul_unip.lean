-- Prove2me | Theorems.hex_b2.hex_d4.Thm_DiscreteGroups_sglob_DzFe_Ez_mul_unip
-- name    : DiscreteGroups.sglob.DzFe.Ez_mul_unip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:00.337323+00:00
-- url     : https://prove2.me/theorems/b2d47d60-fa41-523b-b51d-33509a054373
-- title:
--   Dz Fe: Ez mul unip
-- statement:
--   The Dz Fe construction uses the Ez mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L74-L89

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

theorem DiscreteGroups.sglob.DzFe.Ez_mul_unip (u : Gn g (m + 1))
    (hu : u ∈ GlobalTheory.FiniteGL.unipRadical (ZMod g) (GlobalTheory.FiniteGL.twoBlocks (m + 1) 1)) :
    (Ez : Mt g (m + 1)) * (u : Mt g (m + 1)) = Ez := by sorry
