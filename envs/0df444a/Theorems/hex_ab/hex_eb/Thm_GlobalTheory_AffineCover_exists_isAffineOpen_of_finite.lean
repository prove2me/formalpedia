-- Prove2me | Theorems.hex_ab.hex_eb.Thm_GlobalTheory_AffineCover_exists_isAffineOpen_of_finite
-- name    : GlobalTheory.AffineCover.exists_isAffineOpen_of_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:32:37.34665+00:00
-- url     : https://prove2.me/theorems/abebef19-9b07-4ac1-a004-510aa5ea16ba
-- title:
--   Affine Cover: exists is Affine Open of finite
-- statement:
--   The Affine Cover construction uses the exists is Affine Open of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L107-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RingKrullDimLeOfQuasiFinite.lean#L107-L122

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

theorem GlobalTheory.AffineCover.exists_isAffineOpen_of_finite {K : Type} [Field K] [Infinite K] (φ : K →+* Γ(Y, ⊤)) (hM : M.IsLB)
    {I : Type} [Fintype I] (s : I → M.Sec) (hc : ⨆ i, nonzeroLocus (s i) = ⊤)
    (hs : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (F : Set Y) (hF : F.Finite) :
    ∃ D : Y.Opens, IsAffineOpen D ∧ ∀ y ∈ F, y ∈ D := by sorry
