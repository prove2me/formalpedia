-- Prove2me | Theorems.hex_a8.hex_fb.Thm_LateralTheory_E_LeafProjPf_pull_cpow
-- name    : LateralTheory.E.LeafProjPf.pull_cpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:23.171878+00:00
-- url     : https://prove2.me/theorems/a8fb6294-1ff4-5409-bfdd-159b8cf69fea
-- title:
--   Leaf Proj Pf: pull cpow
-- statement:
--   The Leaf Proj Pf construction uses the pull cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean#L16-L20

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf

theorem LateralTheory.E.LeafProjPf.pull_cpow (hN : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hE : Inv q E') (x : Ht q E' 2 1) (k : ℕ) :
    pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by sorry
