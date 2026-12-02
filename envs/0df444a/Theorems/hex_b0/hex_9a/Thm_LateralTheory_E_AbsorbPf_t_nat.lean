-- Prove2me | Theorems.hex_b0.hex_9a.Thm_LateralTheory_E_AbsorbPf_t_nat
-- name    : LateralTheory.E.AbsorbPf.t_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:54.105561+00:00
-- url     : https://prove2.me/theorems/b09a8a8d-ba0c-5b56-9911-7244b3da496c
-- title:
--   Absorb Pf: t nat
-- statement:
--   The Absorb Pf construction uses the t nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AbsorbPf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AbsorbPf.lean#L17-L21

import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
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
open LateralTheory LateralTheory.E LateralTheory.E.AbsorbPf

theorem LateralTheory.E.AbsorbPf.t_nat {J : Type} [SmallCategory J] {A : CommRingCat.{0}} {D : J ⥤ CommRingCat.{0}}
    (t : (Functor.const J).obj A ⟶ D) {j k : J} (a : j ⟶ k) : t.app j ≫ D.map a = t.app k := by sorry
