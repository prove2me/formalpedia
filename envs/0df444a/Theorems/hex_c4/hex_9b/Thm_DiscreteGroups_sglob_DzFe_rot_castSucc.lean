-- Prove2me | Theorems.hex_c4.hex_9b.Thm_DiscreteGroups_sglob_DzFe_rot_castSucc
-- name    : DiscreteGroups.sglob.DzFe.rot_castSucc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:23.580057+00:00
-- url     : https://prove2.me/theorems/c49b3208-213d-5ca7-acc8-2f27e915d2fb
-- title:
--   Dz Fe: rot cast Succ
-- statement:
--   The Dz Fe construction uses the rot cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L19-L22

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

theorem DiscreteGroups.sglob.DzFe.rot_castSucc (l : Fin m) : finRotate (m + 1) (Fin.castSucc l) = Fin.succ l := by sorry
