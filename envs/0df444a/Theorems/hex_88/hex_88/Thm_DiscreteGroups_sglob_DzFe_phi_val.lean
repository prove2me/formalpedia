-- Prove2me | Theorems.hex_88.hex_88.Thm_DiscreteGroups_sglob_DzFe_phi_val
-- name    : DiscreteGroups.sglob.DzFe.phi_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:06:07.682795+00:00
-- url     : https://prove2.me/theorems/88885b2d-bca6-5722-b4bd-38b51d1bb24c
-- title:
--   Dz Fe: phi val
-- statement:
--   The Dz Fe construction uses the phi val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L117-L120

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

theorem DiscreteGroups.sglob.DzFe.phi_val (j : ℕ) (p : (SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) :
    ((phi j p : Gn g (m + 1)) : Mt g (m + 1)) =
      ((cyc g (m + 1) : Gn g (m + 1)) : Mt g (m + 1)) * (Hp (rvec j p.2.1 p.2.2) * Um p.1) := by sorry
