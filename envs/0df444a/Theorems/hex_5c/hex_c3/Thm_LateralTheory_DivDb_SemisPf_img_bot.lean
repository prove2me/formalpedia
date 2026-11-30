-- Prove2me | Theorems.hex_5c.hex_c3.Thm_LateralTheory_DivDb_SemisPf_img_bot
-- name    : LateralTheory.DivDb.SemisPf.img_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:47.315156+00:00
-- url     : https://prove2.me/theorems/5cc3c244-7a24-58d1-a222-7e7ce20fe6d7
-- title:
--   Semis Pf: img bot
-- statement:
--   The Semis Pf construction uses the img bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SemisPf.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SemisPf.lean#L24-L28

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SemisPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.SemisPf.img_bot {A : Subalgebra C (Mat C N)} : img (⊥ : Ideal A) = ⊥ := by sorry
