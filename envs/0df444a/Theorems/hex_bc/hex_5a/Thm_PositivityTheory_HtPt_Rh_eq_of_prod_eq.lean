-- Prove2me | Theorems.hex_bc.hex_5a.Thm_PositivityTheory_HtPt_Rh_eq_of_prod_eq
-- name    : PositivityTheory.HtPt.Rh.eq_of_prod_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:27:31.77555+00:00
-- url     : https://prove2.me/theorems/bc5a41a1-f0c0-4d54-b6a7-2a98fc5fe5ed
-- title:
--   Rh: eq of prod eq
-- statement:
--   The Rh construction uses the eq of prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EqOfProdEq.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EqOfProdEq.lean#L13-L20

import Mathlib
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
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

theorem PositivityTheory.HtPt.Rh.eq_of_prod_eq {T : Type} [Fintype T] (f g : T → NNReal) (hle : ∀ t, f t ≤ g t)
    (h : ∏ t, f t = ∏ t, g t) (h0 : ∏ t, f t ≠ 0) (t : T) : f t = g t := by sorry
