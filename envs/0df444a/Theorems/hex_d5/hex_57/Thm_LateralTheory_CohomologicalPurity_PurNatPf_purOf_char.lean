-- Prove2me | Theorems.hex_d5.hex_57.Thm_LateralTheory_CohomologicalPurity_PurNatPf_purOf_char
-- name    : LateralTheory.CohomologicalPurity.PurNatPf.purOf_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:23.985373+00:00
-- url     : https://prove2.me/theorems/d5574ae4-ac18-55aa-ac95-e9d4e7016d0a
-- title:
--   Pur Nat Pf: pur Of char
-- statement:
--   The Pur Nat Pf construction uses the pur Of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L64-L74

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

theorem LateralTheory.CohomologicalPurity.PurNatPf.purOf_char {d : ℕ} {P : SP d} (t : Tube P) (q : ℕ) [NeZero q] (hq : IsUnit (q : Γ(P.X, ⊤))) (n i : ℤ)
    (x : Ht q (sch.obj P.Z) n i) (y : Hs q (opn P.U) (n + 2 * d) (i + d)) (e : Ht q t.E n i)
    (he : pull _ (pullback.fst t.π (sch.map P.ι)) (tw q i) n e = pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x)
    (hy : Hs.pull q (abvMap P.U t.π) _ _ y = Hs.act q (P := abv P.U t.π) e (Hs.pull q (abvMap P.U t.π) _ _ (fcl d q P))) :
    purOf t q hq n i x = y := by sorry
