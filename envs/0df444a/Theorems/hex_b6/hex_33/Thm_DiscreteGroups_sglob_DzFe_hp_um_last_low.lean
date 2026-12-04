-- Prove2me | Theorems.hex_b6.hex_33.Thm_DiscreteGroups_sglob_DzFe_hp_um_last_low
-- name    : DiscreteGroups.sglob.DzFe.hp_um_last_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:03:11.646486+00:00
-- url     : https://prove2.me/theorems/b6331bbf-fb08-5dd7-bc69-28cb236bc510
-- title:
--   Dz Fe: hp um last low
-- statement:
--   The Dz Fe construction uses the hp um last low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L106-L115

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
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

theorem DiscreteGroups.sglob.DzFe.hp_um_last_low {j : ℕ} (r : Fin (m + 1) → ZMod g) (N : SIdx m → ZMod g)
    (hr : ∀ l : Fin (m + 1), (l : ℕ) ≤ j → r l = 0) (k : Fin (m + 1)) (hk : (k : ℕ) ≤ j) :
    (Hp r * Um N : Mt g (m + 1)) (Fin.last m) k = 0 := by sorry
