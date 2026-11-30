-- Prove2me | Theorems.hex_6f.hex_d3.Thm_LateralTheory_DivDb_KeyPf_zcl_sub
-- name    : LateralTheory.DivDb.KeyPf.zcl_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:50.435329+00:00
-- url     : https://prove2.me/theorems/6fd34ead-340b-48ef-a651-44546893c2aa
-- title:
--   Key Pf: zcl sub
-- statement:
--   The Key Pf construction uses the zcl sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L49-L49

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_1e.hex_df.Def_Development_EtaleCohomology_DivisorCycles_SumMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.KeyPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.KeyPf.zcl_sub (S : Set (Mat C N)) : S ⊆ Zcl S := by sorry
