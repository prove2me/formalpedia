-- Prove2me | Theorems.hex_d0.hex_ed.Thm_GlobalTheory_CxPts_holo_of_affine
-- name    : GlobalTheory.CxPts.holo_of_affine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:07:02.744313+00:00
-- url     : https://prove2.me/theorems/d0ed429f-8dcf-5c57-8a26-9158e23890d1
-- title:
--   Cx Pts: holo of affine
-- statement:
--   The Cx Pts construction uses the holo of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetJacMatCoordsEqTransitionJacobianDet.lean#L120-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetJacMatCoordsEqTransitionJacobianDet.lean#L120-L144

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CxPts
variable (p : Y ⟶ Sp k) (σ : k →+* ℂ)
variable {p σ} {U W : Y.Opens} {y : CxPts p σ}

theorem GlobalTheory.CxPts.holo_of_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hU : IsAffineOpen U)
    {T : Set E} (hT : IsOpen T) {s : E → CxPts p σ} (hs : ∀ v ∈ T, s v ∈ ptsIn p σ U)
    (hd : ∀ a : Γ(Y, U), DifferentiableOn ℂ (ev p σ U a ∘ s) T) :
    ContinuousOn s T ∧ ∀ (W : Y.Opens) (f : Γ(Y, W)),
      DifferentiableOn ℂ (ev p σ W f ∘ s) (T ∩ s ⁻¹' ptsIn p σ W) := by sorry
