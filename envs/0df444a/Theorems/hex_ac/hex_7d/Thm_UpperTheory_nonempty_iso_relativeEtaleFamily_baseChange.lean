-- Prove2me | Theorems.hex_ac.hex_7d.Thm_UpperTheory_nonempty_iso_relativeEtaleFamily_baseChange
-- name    : UpperTheory.nonempty_iso_relativeEtaleFamily_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:06.965686+00:00
-- url     : https://prove2.me/theorems/ac7dbbba-73a4-48e2-99e2-b88cf7671e68
-- title:
--   Upper Theory: nonempty iso relative Etale Family base Change
-- statement:
--   The Upper Theory construction uses the nonempty iso relative Etale Family base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NonemptyIsoRelativeEtaleFamilyBaseChange.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NonemptyIsoRelativeEtaleFamilyBaseChange.lean#L49-L65

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_ac.hex_45.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NonemptyIsoRelativeEtaleFamilyBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
noncomputable section

theorem UpperTheory.nonempty_iso_relativeEtaleFamily_baseChange :
    ∀ {B Y W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B), Nonempty (gYW p ι ≅ gY (pullback.fst p ι ≫ p)) ∧ Nonempty (gB B ≅ gY (𝟙 B)) ∧ Nonempty (gBW ι ≅ gY ι) := by sorry
