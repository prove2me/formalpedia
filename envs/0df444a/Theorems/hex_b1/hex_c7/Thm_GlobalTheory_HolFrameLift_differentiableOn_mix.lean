-- Prove2me | Theorems.hex_b1.hex_c7.Thm_GlobalTheory_HolFrameLift_differentiableOn_mix
-- name    : GlobalTheory.HolFrameLift.differentiableOn_mix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:38:41.864243+00:00
-- url     : https://prove2.me/theorems/b1c7faab-b02a-517e-b78c-5d49afcb4a19
-- title:
--   Hol Frame Lift: differentiable On mix
-- statement:
--   The Hol Frame Lift construction uses the differentiable On mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L128-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L128-L150

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
variable {r : ℕ} (p : Fin r → Prop) [DecidablePred p]
variable {A P : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.HolFrameLift.differentiableOn_mix {B : Set ℂ} {A : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hA : ∀ w ∈ B, (A w).det ≠ 0) (hQ : ∀ w ∈ B, (mixCol p (A w) P).det ≠ 0)
    (hc : ∀ a, p a → ∀ k, DifferentiableOn ℂ (fun w => A w k a) B)
    (hr : ∀ a, ¬ p a → ∀ k, DifferentiableOn ℂ (fun w => (A w)⁻¹ a k) B) (i j : Fin r) :
    DifferentiableOn ℂ (fun w => (mixCol p (A w) P * (mixRow p (A w) P)⁻¹) i j) B := by sorry
