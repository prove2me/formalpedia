-- Prove2me | Theorems.hex_c9.hex_0f.Thm_LateralTheory_E_LevelsPf_pull_iso_bij
-- name    : LateralTheory.E.LevelsPf.pull_iso_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:58.642582+00:00
-- url     : https://prove2.me/theorems/c90f6421-cb56-5947-9619-a10161b0efb0
-- title:
--   Levels Pf: pull iso bij
-- statement:
--   The Levels Pf construction uses the pull iso bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration.lean#L16-L22

import Definitions.hex_09.hex_0b.Def_Development_EtaleCohomology_EtaleSheaves_TruncCokPf
import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf

theorem LateralTheory.E.LevelsPf.pull_iso_bij (R : Type) [CommRing R] {E E' : Spc} (a : E ≅ E') (F : Shv R) (n : ℤ) :
    Function.Bijective (pull R a.hom F n) := by sorry
