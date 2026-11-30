-- Prove2me | Theorems.hex_b1.hex_21.Thm_LateralTheory_CohomologicalPurity_Bd_tri_zero
-- name    : LateralTheory.CohomologicalPurity.Bd.tri_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:13.841553+00:00
-- url     : https://prove2.me/theorems/b1216d7a-29d2-5de6-ac68-32da7dde58d4
-- title:
--   Bd: tri zero
-- statement:
--   The Bd construction uses the tri zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L59-L60

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.tri_zero {n : ℤ} : Tri i l r (0 : Cocycle A I n) 0 (0 : Cocycle D I (n + 1)) := by sorry
