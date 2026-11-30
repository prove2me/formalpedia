-- Prove2me | Theorems.hex_6f.hex_29.Thm_LateralTheory_CohomologicalPurity_chains_zero
-- name    : LateralTheory.CohomologicalPurity.chains_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:16.461672+00:00
-- url     : https://prove2.me/theorems/6f29c35f-dfe6-5d66-a14d-547bd72061bf
-- title:
--   Cohomological Purity: chains zero
-- statement:
--   The Cohomological Purity construction uses the chains zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L117-L118

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.chains_zero {j : ℤ} (hj : ¬ ∃ p : ℕ, j = -(p : ℤ)) (X : Spc) : IsZero (((chains R).obj X).X j) := by sorry
