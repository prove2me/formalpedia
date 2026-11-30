-- Prove2me | Theorems.hex_66.hex_65.Thm_ReciprocityTheory_PGsh_Ainf_ainfTower_isDomain
-- name    : ReciprocityTheory.PGsh.Ainf.ainfTower_isDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T16:28:45.913824+00:00
-- url     : https://prove2.me/theorems/66659a47-1106-42b3-988e-5eba2a2b64a8
-- title:
--   Ainf: ainf Tower is Domain
-- statement:
--   The Ainf construction uses the ainf Tower is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AinfTower.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/AinfTower.lean#L228-L230

import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_c8.hex_d6.Def_ReciprocityTheory_DualLattices_ThmAFull
import Definitions.hex_2d.hex_f0.Def_ReciprocityTheory_DualLattices_AinfTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open ReciprocityTheory ReciprocityTheory.PGsh
open ReciprocityTheory.PGsh.Ainf
variable (p : ℕ) [hp : Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
variable (hv : v.Integers O) (ε : PreTilt O p)
  (hε : IsPrimitiveRoot (((frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p)
include hv hε

theorem ReciprocityTheory.PGsh.Ainf.ainfTower_isDomain : IsDomain ((ainfTower p O hv ε hε).O : Type) := by sorry
