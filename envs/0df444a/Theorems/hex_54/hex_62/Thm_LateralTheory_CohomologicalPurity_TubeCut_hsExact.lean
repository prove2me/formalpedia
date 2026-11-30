-- Prove2me | Theorems.hex_54.hex_62.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsExact
-- name    : LateralTheory.CohomologicalPurity.TubeCut.hsExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:15.030324+00:00
-- url     : https://prove2.me/theorems/5462ad97-c14b-55b0-a184-0f72b2bbf923
-- title:
--   Tube Cut: hs Exact
-- statement:
--   The Tube Cut construction uses the hs Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L77-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L77-L97

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_a4.hex_61.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSplitPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {C : Type*} [Category C] [Abelian C] {A B D Q I : CochainComplex C ℤ}

theorem LateralTheory.CohomologicalPurity.TubeCut.hsExact {r : B ⟶ D} {s : D ⟶ B} {p : D ⟶ Q} (hrs : r ≫ s = 𝟙 _) (hr : r ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hr)) (n : ℤ) (x : CohomologyClass D I n)
    (hx : cpre (Cocycle.ofHom r) I n n (zero_add n) x = 0) :
    ∃ y, cpre (Cocycle.ofHom p) I n n (zero_add n) y = x := by sorry
