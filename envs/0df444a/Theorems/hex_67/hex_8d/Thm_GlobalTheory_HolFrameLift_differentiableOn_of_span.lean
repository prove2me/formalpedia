-- Prove2me | Theorems.hex_67.hex_8d.Thm_GlobalTheory_HolFrameLift_differentiableOn_of_span
-- name    : GlobalTheory.HolFrameLift.differentiableOn_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:39:17.440963+00:00
-- url     : https://prove2.me/theorems/678d2dfe-a0fc-5c31-a176-4b88862301d3
-- title:
--   Hol Frame Lift: differentiable On of span
-- statement:
--   The Hol Frame Lift construction uses the differentiable On of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L154-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L154-L176

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolFrameLift
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.HolFrameLift.differentiableOn_of_span {E : Type} [Field E] {r : ℕ} {B : Set ℂ}
    (S : Set (Fin r → E)) (hS : Submodule.span E S = ⊤) (σ : E → ℂ)
    (Φ : ℂ → (Fin r → E) → ℂ) (ha : ∀ n v w, Φ n (v + w) = Φ n v + Φ n w)
    (hs : ∀ n (c : E) v, Φ n (c • v) = σ c * Φ n v) (hσ : σ 0 = 0)
    (h : ∀ v ∈ S, DifferentiableOn ℂ (fun n => Φ n v) B) (v : Fin r → E) :
    DifferentiableOn ℂ (fun n => Φ n v) B := by sorry
