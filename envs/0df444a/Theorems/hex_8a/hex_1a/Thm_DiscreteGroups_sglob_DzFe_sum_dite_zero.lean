-- Prove2me | Theorems.hex_8a.hex_1a.Thm_DiscreteGroups_sglob_DzFe_sum_dite_zero
-- name    : DiscreteGroups.sglob.DzFe.sum_dite_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:57:02.870047+00:00
-- url     : https://prove2.me/theorems/8a1afdd9-5a40-553b-abb3-268e776f67f9
-- title:
--   Dz Fe: sum dite zero
-- statement:
--   The Dz Fe construction uses the sum dite zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L133-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L133-L138

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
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
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.sum_dite_zero {α β : Type} [Fintype α] [AddCommMonoid β] (p : α → Prop) [DecidablePred p]
    (f : (a : α) → p a → β) : ∑ a, (if h : p a then f a h else 0) = ∑ a : {a // p a}, f a.1 a.2 := by sorry
