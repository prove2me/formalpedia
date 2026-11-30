-- Prove2me | Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull
-- name    : LateralTheory.CohomologicalPurity.Cl.pull_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:22.035017+00:00
-- url     : https://prove2.me/theorems/60fc0124-8902-5d5a-b0b8-14dc122a14d8
-- title:
--   Cl: pull pull
-- statement:
--   The Cl construction uses the pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L151-L158

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr

theorem LateralTheory.CohomologicalPurity.Cl.pull_pull {q : ℕ} {X'' X' X : Scheme.{0}} (f : X'' ⟶ X') (g : X' ⟶ X) {k : X'' ⟶ X} (e : f ≫ g = k) (U'' U' U)
    (h h' h'') (n i : ℤ) (c : Hs q (opn U) n i) :
    Hs.pull q (opnMap f U'' U' h) n i (Hs.pull q (opnMap g U' U h') n i c) = Hs.pull q (opnMap k U'' U h'') n i c := by sorry
