-- Prove2me | Theorems.hex_81.hex_f4.Thm_LateralTheory_CohomologicalPurity_PurProjPf_act_cup
-- name    : LateralTheory.CohomologicalPurity.PurProjPf.act_cup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:43:25.62799+00:00
-- url     : https://prove2.me/theorems/81f48d28-0c76-5b65-994b-175144ac5b50
-- title:
--   Pur Proj Pf: act cup
-- statement:
--   The Pur Proj Pf construction uses the act cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L36-L40

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_3d.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActNatPf
import Definitions.hex_bb.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurProjPf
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
open LateralTheory.CohomologicalPurity.PurProjPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurProjPf.act_cup (hA : DivisorNaturality) (hR : DivisorRingCompatibility) (q : ℕ) [NeZero q] {P : Arrow Spc} {n m k i j l : ℤ}
    (x : Ht q P.right n i) (y : Ht q P.right m j) (c : Hs q P k l) :
    Hs.act q (cup q x y) c = HsCast (by ring) (by ring) (Hs.act q x (Hs.act q y c)) := by sorry
