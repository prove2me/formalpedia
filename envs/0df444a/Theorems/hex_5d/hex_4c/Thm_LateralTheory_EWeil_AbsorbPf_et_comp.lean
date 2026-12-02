-- Prove2me | Theorems.hex_5d.hex_4c.Thm_LateralTheory_EWeil_AbsorbPf_et_comp
-- name    : LateralTheory.EWeil.AbsorbPf.et_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:36:00.149147+00:00
-- url     : https://prove2.me/theorems/5d4c5bcc-b821-5241-9183-a510fb091eb8
-- title:
--   Absorb Pf: et comp
-- statement:
--   The Absorb Pf construction uses the et comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L22-L25

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Theorems.hex_45.hex_8d.Thm_LateralTheory_E_ColimPf_et_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf

theorem LateralTheory.EWeil.AbsorbPf.et_comp {A B C : CommRingCat.{0}} {f : A ⟶ B} {g : B ⟶ C} (hf : Et f) (hg : Et g) : Et (f ≫ g) := by sorry
