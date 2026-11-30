-- Prove2me | Theorems.hex_4c.hex_d0.Thm_PositivityTheory_HtPt_Rh_mul_eq_smul_one_symm
-- name    : PositivityTheory.HtPt.Rh.mul_eq_smul_one_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:27:44.94091+00:00
-- url     : https://prove2.me/theorems/4cd08c65-11c1-4455-9632-451b5f3f3174
-- title:
--   Rh: mul eq smul one symm
-- statement:
--   The Rh construction uses the mul eq smul one symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MulEqSmulOneSymm.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MulEqSmulOneSymm.lean#L8-L22

import Mathlib
import Definitions.hex_92.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MulEqSmulOneSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh

theorem PositivityTheory.HtPt.Rh.mul_eq_smul_one_symm {R n : Type} [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {c : R} (hc : c ≠ 0) (h : A * B = c • (1 : Matrix n n R)) :
    B * A = c • (1 : Matrix n n R) := by sorry
