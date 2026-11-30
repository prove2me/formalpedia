-- Prove2me | Theorems.hex_8e.hex_fb.Thm_GlobalTheory_AffineCover_exists_affine_le_coheight
-- name    : GlobalTheory.AffineCover.exists_affine_le_coheight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:39:22.320546+00:00
-- url     : https://prove2.me/theorems/8efb151d-16c0-5b19-8967-ea972b3bf851
-- title:
--   Affine Cover: exists affine le coheight
-- statement:
--   The Affine Cover construction uses the exists affine le coheight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L124-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L124-L149

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}

theorem GlobalTheory.AffineCover.exists_affine_le_coheight {X : Scheme.{0}} [NoetherianSpace X]
    (h : ∀ F : Set X, F.Finite → ∃ D : X.Opens, IsAffineOpen D ∧ ∀ y ∈ F, y ∈ D) (n : ℕ) :
    ∃ D : Fin n → X.Opens, (∀ i, IsAffineOpen (D i)) ∧
      ∀ x : X, x ∉ ⨆ i, D i → (n : ℕ∞) ≤ Order.coheight x := by sorry
