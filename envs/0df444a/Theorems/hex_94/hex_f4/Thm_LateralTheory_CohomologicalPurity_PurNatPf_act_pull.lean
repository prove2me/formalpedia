-- Prove2me | Theorems.hex_94.hex_f4.Thm_LateralTheory_CohomologicalPurity_PurNatPf_act_pull
-- name    : LateralTheory.CohomologicalPurity.PurNatPf.act_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:22.630164+00:00
-- url     : https://prove2.me/theorems/94f4199c-bd31-5943-8d55-fb687f17ce06
-- title:
--   Pur Nat Pf: act pull
-- statement:
--   The Pur Nat Pf construction uses the act pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L26-L31

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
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
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurNatPf.act_pull (hN : DivisorNaturality) (q : ℕ) [NeZero q] {P' P : Arrow Spc} (ψ : P' ⟶ P) {n m i j : ℤ} (a : Ht q P.right n i)
    (b : Hs q P m j) : Hs.pull q ψ _ _ (Hs.act q a b) = Hs.act q (pull _ ψ.right _ _ a) (Hs.pull q ψ _ _ b) := by sorry
