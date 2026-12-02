-- Prove2me | Theorems.hex_b9.hex_6f.Thm_LateralTheory_EWeil_AbsorbPf_id_val
-- name    : LateralTheory.EWeil.AbsorbPf.id_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:35:59.569823+00:00
-- url     : https://prove2.me/theorems/b96f3cfc-03a2-573e-bb0c-4167010664b4
-- title:
--   Absorb Pf: id val
-- statement:
--   The Absorb Pf construction uses the id val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L56-L56

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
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
variable {A : CommRingCat.{0}} {Ω : Type} [Field Ω] (ι : A →+* Ω) {N : Type} (M : N → CommRingCat.{0})
  (tM : ∀ n, A ⟶ M n)
variable {ι M tM}

theorem LateralTheory.EWeil.AbsorbPf.id_val (X : Obj ι M tM) : (show Hm X X from 𝟙 X).1 = 𝟙 _ := by sorry

attribute [defeq] LateralTheory.EWeil.AbsorbPf.id_val
