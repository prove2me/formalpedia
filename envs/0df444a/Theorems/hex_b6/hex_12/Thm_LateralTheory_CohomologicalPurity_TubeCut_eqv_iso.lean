-- Prove2me | Theorems.hex_b6.hex_12.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_iso
-- name    : LateralTheory.CohomologicalPurity.TubeCut.eqv_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:43.817836+00:00
-- url     : https://prove2.me/theorems/b61227f8-5912-565d-99c2-0af5de7713a8
-- title:
--   Tube Cut: eqv iso
-- statement:
--   The Tube Cut construction uses the eqv iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L146-L148

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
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
attribute [instance] Sys.ord
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.TubeCut.eqv_iso {R : Type} [CommRing R] {E' E : Spc} (f : E' ⟶ E) [IsIso f] (F : Shv R) : Eqv R f F := by sorry
