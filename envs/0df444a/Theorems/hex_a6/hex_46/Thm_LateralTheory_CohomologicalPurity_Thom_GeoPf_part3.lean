-- Prove2me | Theorems.hex_a6.hex_46.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part3
-- name    : LateralTheory.CohomologicalPurity.Thom.GeoPf.part3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:38.556039+00:00
-- url     : https://prove2.me/theorems/a6466d07-61c9-556e-97b8-4d189c8fe5e6
-- title:
--   Geo Pf: part3
-- statement:
--   The Geo Pf construction uses the part3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L23-L37

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf

theorem LateralTheory.CohomologicalPurity.Thom.GeoPf.part3 (d : ℕ) (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (x : Fin d → A) :
    spMap φ ≫ Pj.pt (vec1 x) = Pj.pt (vec1 (φ ∘ x)) := by sorry
