-- Prove2me | Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc
-- name    : LateralTheory.E.t_E2Cut.IsLine.bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:56.758554+00:00
-- url     : https://prove2.me/theorems/a2e23b73-6808-5bbc-b031-e9e32e97d637
-- title:
--   Is Line: bc
-- statement:
--   The Is Line construction uses the bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L115-L120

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

theorem LateralTheory.E.t_E2Cut.IsLine.bc {L S L' S' : Scheme.{0}} {l : L ⟶ S} (h : IsLine l) {a : L' ⟶ L} {l' : L' ⟶ S'} {t : S' ⟶ S}
    (w : IsPullback a l' l t) : IsLine l' := by sorry
