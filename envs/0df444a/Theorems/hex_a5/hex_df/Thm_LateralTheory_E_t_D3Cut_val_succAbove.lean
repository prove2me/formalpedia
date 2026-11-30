-- Prove2me | Theorems.hex_a5.hex_df.Thm_LateralTheory_E_t_D3Cut_val_succAbove
-- name    : LateralTheory.E.t_D3Cut.val_succAbove
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:39.816763+00:00
-- url     : https://prove2.me/theorems/a5df66f1-7e46-5d2b-abe7-ae7b69311589
-- title:
--   t D3 Cut: val succ Above
-- statement:
--   The t D3 Cut construction uses the val succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L115-L119

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut

theorem LateralTheory.E.t_D3Cut.val_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin n) : (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by sorry
