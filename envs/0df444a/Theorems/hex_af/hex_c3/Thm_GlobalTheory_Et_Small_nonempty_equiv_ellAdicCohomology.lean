-- Prove2me | Theorems.hex_af.hex_c3.Thm_GlobalTheory_Et_Small_nonempty_equiv_ellAdicCohomology
-- name    : GlobalTheory.Et.Small.nonempty_equiv_ellAdicCohomology
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:34.523743+00:00
-- url     : https://prove2.me/theorems/afc30d6d-ce96-545c-946c-7a6cccc2f265
-- title:
--   Small: nonempty equiv ell Adic Cohomology
-- statement:
--   The Small construction uses the nonempty equiv ell Adic Cohomology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L239-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L239-L256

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
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.Small.nonempty_equiv_ellAdicCohomology (l : ℕ) [Fact l.Prime] (X : Scheme.{0}) (n : ℕ) :
    Nonempty (H ℤ_[l] n X ≃+ X.EllAdicCohomology l n) := by sorry
