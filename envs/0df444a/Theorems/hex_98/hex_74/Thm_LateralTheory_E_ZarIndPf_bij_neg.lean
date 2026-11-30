-- Prove2me | Theorems.hex_98.hex_74.Thm_LateralTheory_E_ZarIndPf_bij_neg
-- name    : LateralTheory.E.ZarIndPf.bij_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:25.466221+00:00
-- url     : https://prove2.me/theorems/9874ec37-5fcd-5b8e-bb6e-03648ee61d26
-- title:
--   Zar Ind Pf: bij neg
-- statement:
--   The Zar Ind Pf construction uses the bij neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L59-L63

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.ZarIndPf

theorem LateralTheory.E.ZarIndPf.bij_neg (hH : Hyp) {q : ℕ} {i n : ℤ} (hn : n < 0) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (U : S.Opens) :
    Bij q i n f p U := by sorry
