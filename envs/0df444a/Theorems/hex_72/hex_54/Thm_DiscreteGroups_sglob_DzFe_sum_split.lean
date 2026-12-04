-- Prove2me | Theorems.hex_72.hex_54.Thm_DiscreteGroups_sglob_DzFe_sum_split
-- name    : DiscreteGroups.sglob.DzFe.sum_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:11.143321+00:00
-- url     : https://prove2.me/theorems/72545963-bbe4-5720-8a4b-4f6d8e27b071
-- title:
--   Dz Fe: sum split
-- statement:
--   The Dz Fe construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L50-L56

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
import Definitions.hex_b7.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCard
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

theorem DiscreteGroups.sglob.DzFe.sum_split (j : ℕ) (f : ZMod g → ℂ) :
    ∑ b : JIdx m j → ZMod g, f (b (j0 m j)) =
      (Fintype.card ({i : JIdx m j // i ≠ j0 m j} → ZMod g) : ℂ) * ∑ s : ZMod g, f s := by sorry
