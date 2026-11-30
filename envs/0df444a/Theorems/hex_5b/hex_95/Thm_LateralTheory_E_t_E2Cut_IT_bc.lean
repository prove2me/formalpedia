-- Prove2me | Theorems.hex_5b.hex_95.Thm_LateralTheory_E_t_E2Cut_IT_bc
-- name    : LateralTheory.E.t_E2Cut.IT.bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:52.469604+00:00
-- url     : https://prove2.me/theorems/5b95623a-4c4c-5b7a-bdb4-6830ffee53fe
-- title:
--   IT: bc
-- statement:
--   The IT construction uses the bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L159-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L159-L169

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

theorem LateralTheory.E.t_E2Cut.IT.bc {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) {S' : Scheme.{0}} (t : S' ⟶ S) :
    ∀ {X' : Scheme.{0}} {a : X' ⟶ X} {p' : X' ⟶ S'}, IsPullback a p' p t → IT p' := by sorry
