-- Prove2me | Theorems.hex_b2.hex_2a.Thm_DiscreteGroups_sglob_DzFe_card_WIdx
-- name    : DiscreteGroups.sglob.DzFe.card_WIdx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:09.393461+00:00
-- url     : https://prove2.me/theorems/b22ae8de-9674-5e44-8196-2840fb042439
-- title:
--   Dz Fe: card WIdx
-- statement:
--   The Dz Fe construction uses the card WIdx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCard.lean#L44-L48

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

theorem DiscreteGroups.sglob.DzFe.card_WIdx (j : ℕ) : Fintype.card (WIdx m j) = m - 1 - j := by sorry
