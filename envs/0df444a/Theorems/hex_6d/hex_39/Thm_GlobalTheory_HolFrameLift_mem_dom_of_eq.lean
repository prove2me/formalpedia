-- Prove2me | Theorems.hex_6d.hex_39.Thm_GlobalTheory_HolFrameLift_mem_dom_of_eq
-- name    : GlobalTheory.HolFrameLift.mem_dom_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:39:17.769122+00:00
-- url     : https://prove2.me/theorems/6d39c901-6299-586e-be77-025578287be5
-- title:
--   Hol Frame Lift: mem dom of eq
-- statement:
--   The Hol Frame Lift construction uses the mem dom of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L261-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L261-L291

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.HolFrameLift.mem_dom_of_eq {x y : Frame X.Ψ r} (hx : x ∈ X.dom) (hy : ∀ τ, (mat y τ).det ≠ 0)
    (hc : ∀ τ, ∀ a : Fin r, (a : ℕ) < X.p0 → ∀ k, mat y τ k a = mat x τ k a)
    (hr : ∀ τ, ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → ∀ k, (mat y τ)⁻¹ a k = (mat x τ)⁻¹ a k) :
    y ∈ X.dom := by sorry
