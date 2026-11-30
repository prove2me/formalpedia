-- Prove2me | Theorems.hex_b4.hex_a1.Thm_GlobalTheory_Et_Small_freeOnEquiv_comp
-- name    : GlobalTheory.Et.Small.freeOnEquiv_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:33.94447+00:00
-- url     : https://prove2.me/theorems/b4a14ec2-bcec-5a40-82ff-b1e5ace82301
-- title:
--   Small: free On Equiv comp
-- statement:
--   The Small construction uses the free On Equiv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L222-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L222-L223

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable (R : Type) [CommRing R]

theorem GlobalTheory.Et.Small.freeOnEquiv_comp (X : Scheme.{0}) {F G : Shv R} (g : (freeOn R).obj X ⟶ F) (f : F ⟶ G) :
    freeOnEquiv R X G (g ≫ f) = f.hom.app (op X) (freeOnEquiv R X F g) := by sorry
