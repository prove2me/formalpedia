-- Prove2me | Theorems.hex_51.hex_6f.Thm_LateralTheory_CohomologicalPurity_Thom_pull_cpow
-- name    : LateralTheory.CohomologicalPurity.Thom.pull_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:17.015078+00:00
-- url     : https://prove2.me/theorems/516f3cd8-520b-5c69-bf24-357f8bba0e18
-- title:
--   Thom: pull cpow
-- statement:
--   The Thom construction uses the pull cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L12-L16

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_56.hex_68.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauUPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.pull_cpow (h6 : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hI : Inv q E')
    (x : Ht q E' 2 1) (k : ℕ) : pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by sorry
