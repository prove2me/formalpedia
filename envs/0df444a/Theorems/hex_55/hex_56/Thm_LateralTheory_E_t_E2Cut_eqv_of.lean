-- Prove2me | Theorems.hex_55.hex_56.Thm_LateralTheory_E_t_E2Cut_eqv_of
-- name    : LateralTheory.E.t_E2Cut.eqv_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:59.681139+00:00
-- url     : https://prove2.me/theorems/5556adee-7230-5964-9cc6-08dcdd45b04f
-- title:
--   t E2 Cut: eqv of
-- statement:
--   The t E2 Cut construction uses the eqv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L179-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L179-L189

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.eqv_of (h9 : A9) {q : ℕ} {i : ℤ} {E E' : Spc} (f : E ⟶ E') (h0 : Function.Bijective (pull _ f (tw q i) 0))
    (h : ∀ n, 0 < n → Subsingleton (Ht q E n i)) (h' : ∀ n, 0 < n → Subsingleton (Ht q E' n i)) : Eqv _ f (tw q i) := by sorry
