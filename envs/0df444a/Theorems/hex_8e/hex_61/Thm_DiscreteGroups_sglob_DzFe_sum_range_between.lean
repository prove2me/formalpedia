-- Prove2me | Theorems.hex_8e.hex_61.Thm_DiscreteGroups_sglob_DzFe_sum_range_between
-- name    : DiscreteGroups.sglob.DzFe.sum_range_between
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:22.099134+00:00
-- url     : https://prove2.me/theorems/8e61f8b0-a540-57ec-8032-bdf9cad2052c
-- title:
--   Dz Fe: sum range between
-- statement:
--   The Dz Fe construction uses the sum range between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L35-L42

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

theorem DiscreteGroups.sglob.DzFe.sum_range_between (n j m : ℕ) :
    ∑ x ∈ Finset.range n, (if j < x ∧ x < m then 1 else 0) = min n m - min n (j + 1) := by sorry
