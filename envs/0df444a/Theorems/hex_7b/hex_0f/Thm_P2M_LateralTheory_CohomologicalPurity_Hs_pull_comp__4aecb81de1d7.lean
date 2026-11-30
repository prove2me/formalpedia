-- Prove2me | Theorems.hex_7b.hex_0f.Thm_P2M_LateralTheory_CohomologicalPurity_Hs_pull_comp__4aecb81de1d7
-- name    : P2M_LateralTheory_CohomologicalPurity_Hs_pull_comp__4aecb81de1d7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:30.617505+00:00
-- url     : https://prove2.me/theorems/7b0f2d61-ddc4-5d71-947b-2dea812ced4e
-- title:
--   P2 M Lateral Theory Cohomological Purity Hs pull comp  4aecb81de1d7: P2 M Lateral Theory Cohomological Purity Hs pull comp  4aecb81de1d7
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Hs pull comp  4aecb81de1d7 construction uses the P2 M Lateral Theory Cohomological Purity Hs pull comp  4aecb81de1d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L42-L46

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem P2M_LateralTheory_CohomologicalPurity_Hs_pull_comp__4aecb81de1d7 (q : ℕ) {P'' P' P : Arrow Spc} (φ : P'' ⟶ P') (ψ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull q (φ ≫ ψ) n i x = Hs.pull q φ n i (Hs.pull q ψ n i x) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Hs».«pull_comp'» := P2M_LateralTheory_CohomologicalPurity_Hs_pull_comp__4aecb81de1d7
