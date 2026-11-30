-- Prove2me | Theorems.hex_5d.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_monomial_ba3d44ef6b9f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_monomial_ba3d44ef6b9f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:51:58.062537+00:00
-- url     : https://prove2.me/theorems/5db18af5-d8fa-5bf8-9ff1-322e29c6bdaa
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num monomial ba3d44ef6b9f: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num monomial ba3d44ef6b9f
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num monomial ba3d44ef6b9f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num monomial ba3d44ef6b9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L58-L62

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (n : ℕ)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_monomial_ba3d44ef6b9f {r : ℕ} (deg : Fin r → K → ℤ) (μ : Fin r →₀ ℕ) (a : ℤ) :
    polyNum I V n deg (monomial μ a) = a * listNum I V n (monoList deg μ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«polyNum_monomial» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_monomial_ba3d44ef6b9f
