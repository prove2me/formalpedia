-- Prove2me | Theorems.hex_85.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_of_mul_eq_pow_ff451d441d56
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_of_mul_eq_pow_ff451d441d56
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:06.075886+00:00
-- url     : https://prove2.me/theorems/850ec5e4-5398-5054-bc10-79f0cf3298fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near of mul eq pow ff451d441d56: P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near of mul e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near of mul eq pow ff451d441d56 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near of mul eq pow ff451d441d56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtGenUniform.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtGenUniform.lean#L24-L39

import Mathlib
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_eb.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtGenUniform
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_43.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtFibreLift
import Definitions.hex_32.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartNakayamaGen
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_b2.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PClosedPtGenUniform
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_pow_d8f8cabc5022

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Inter.AvoidRing (isMultiHomog_mul isMultiHomog_pow)
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ClosedPtGenUniform
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_of_mul_eq_pow_ff451d441d56 {d : K → ℤ} {a q b : MRingOver S ι} {α β δ : K → ℕ} {m : ℕ}
    (h : GenNear S ι 𝓜 d a α) (hq : IsMultiHomog q β) (hab : a * q = b ^ m) (hdeg : m • δ = α + β) :
    GenNear S ι 𝓜 d b δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ClosedPtGenUniform».«genNear_of_mul_eq_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_of_mul_eq_pow_ff451d441d56
