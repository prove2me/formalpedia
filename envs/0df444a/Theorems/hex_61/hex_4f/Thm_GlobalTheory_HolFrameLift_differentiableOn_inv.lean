-- Prove2me | Theorems.hex_61.hex_4f.Thm_GlobalTheory_HolFrameLift_differentiableOn_inv
-- name    : GlobalTheory.HolFrameLift.differentiableOn_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:38:43.438946+00:00
-- url     : https://prove2.me/theorems/614f3d6f-5e53-5caa-b777-2001a541a436
-- title:
--   Hol Frame Lift: differentiable On inv
-- statement:
--   The Hol Frame Lift construction uses the differentiable On inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L109-L126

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
variable {r : ℕ} (p : Fin r → Prop) [DecidablePred p]
variable {A P : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.HolFrameLift.differentiableOn_inv {B : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun w => M w i j) B) (hd : ∀ w ∈ B, (M w).det ≠ 0) (i j : Fin r) :
    DifferentiableOn ℂ (fun w => (M w)⁻¹ i j) B := by sorry
