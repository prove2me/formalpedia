-- Prove2me | Theorems.hex_5b.hex_ae.Thm_DiscreteGroups_sglob_DzFe_hp_um_row
-- name    : DiscreteGroups.sglob.DzFe.hp_um_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:15.009017+00:00
-- url     : https://prove2.me/theorems/5bae42b1-b6ff-5d7e-ad9e-884b0fcb5456
-- title:
--   Dz Fe: hp um row
-- statement:
--   The Dz Fe construction uses the hp um row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L100-L104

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

theorem DiscreteGroups.sglob.DzFe.hp_um_row (r : Fin (m + 1) → ZMod g) (N : SIdx m → ZMod g) (i : Fin (m + 1)) (hi : i ≠ Fin.last m)
    (k : Fin (m + 1)) : (Hp r * Um N : Mt g (m + 1)) i k = Um N i k := by sorry
