-- Prove2me | Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc
-- name    : LateralTheory.E.t_E2Cut.IL.bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:57.006193+00:00
-- url     : https://prove2.me/theorems/958a56a9-0fcc-5674-8be7-eabba7378db2
-- title:
--   IL: bc
-- statement:
--   The IL construction uses the bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L122-L129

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

theorem LateralTheory.E.t_E2Cut.IL.bc {Z S Z' S' : Scheme.{0}} {c : Z ⟶ S} (h : IL c) {a : Z' ⟶ Z} {c' : Z' ⟶ S'} {t : S' ⟶ S}
    (w : IsPullback a c' c t) : IL c' := by sorry
