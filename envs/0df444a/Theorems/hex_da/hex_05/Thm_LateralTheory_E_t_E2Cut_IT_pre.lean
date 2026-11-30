-- Prove2me | Theorems.hex_da.hex_05.Thm_LateralTheory_E_t_E2Cut_IT_pre
-- name    : LateralTheory.E.t_E2Cut.IT.pre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:43:02.016884+00:00
-- url     : https://prove2.me/theorems/da051fb4-fffe-5e86-a757-a6be45c6da9a
-- title:
--   IT: pre
-- statement:
--   The IT construction uses the pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L154-L157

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

theorem LateralTheory.E.t_E2Cut.IT.pre {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) {W : Scheme.{0}} (v : W ⟶ X) (hv : IsIntegralHom v) : IT (v ≫ p) := by sorry
