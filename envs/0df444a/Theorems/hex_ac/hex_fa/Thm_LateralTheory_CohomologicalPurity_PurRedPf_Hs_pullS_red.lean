-- Prove2me | Theorems.hex_ac.hex_fa.Thm_LateralTheory_CohomologicalPurity_PurRedPf_Hs_pullS_red
-- name    : LateralTheory.CohomologicalPurity.PurRedPf.Hs.pullS_red
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:00.273133+00:00
-- url     : https://prove2.me/theorems/acfa9528-49a9-5a5c-bf37-7f2532027c2e
-- title:
--   Hs: pull S red
-- statement:
--   The Hs construction uses the pull S red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurRedPf.lean#L30-L34

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurRedPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurRedPf.Hs.pullS_red (q r : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull r φ n i (redS q r P n i x) = redS q r P' n i (Hs.pull q φ n i x) := by sorry
