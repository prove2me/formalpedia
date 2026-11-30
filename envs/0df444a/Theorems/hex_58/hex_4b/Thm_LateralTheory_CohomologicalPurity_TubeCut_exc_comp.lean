-- Prove2me | Theorems.hex_58.hex_4b.Thm_LateralTheory_CohomologicalPurity_TubeCut_exc_comp
-- name    : LateralTheory.CohomologicalPurity.TubeCut.exc_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:31.606885+00:00
-- url     : https://prove2.me/theorems/584bc2fb-c617-54a3-98aa-0de5fda69672
-- title:
--   Tube Cut: exc comp
-- statement:
--   The Tube Cut construction uses the exc comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTubeCut.lean#L136-L139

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

theorem LateralTheory.CohomologicalPurity.TubeCut.exc_comp (q : ℕ) {P'' P' P : Arrow Spc} {φ : P'' ⟶ P'} {ψ : P' ⟶ P} (h : Exc q φ) (h' : Exc q ψ) : Exc q (φ ≫ ψ) := by sorry
