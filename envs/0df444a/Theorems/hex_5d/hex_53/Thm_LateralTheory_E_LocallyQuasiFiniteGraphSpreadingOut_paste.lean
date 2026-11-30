-- Prove2me | Theorems.hex_5d.hex_53.Thm_LateralTheory_E_LocallyQuasiFiniteGraphSpreadingOut_paste
-- name    : LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.paste
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:17.792318+00:00
-- url     : https://prove2.me/theorems/5d53623d-6a94-5b2d-ad81-4325b5529792
-- title:
--   Locally Quasi Finite Graph Spreading Out: paste
-- statement:
--   The Locally Quasi Finite Graph Spreading Out construction uses the paste property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L21-L26

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut

theorem LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.paste {A B K X : Scheme.{0}} (p : X ⟶ K) (a : A ⟶ B) (b : B ⟶ K) (c : A ⟶ K) (h : a ≫ b = c) :
    IsPullback (cmp p a b c h) (pullback.fst c p) (pullback.fst b p) a := by sorry
