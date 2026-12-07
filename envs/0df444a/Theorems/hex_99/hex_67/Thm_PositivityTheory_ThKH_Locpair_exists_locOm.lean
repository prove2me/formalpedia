-- Prove2me | Theorems.hex_99.hex_67.Thm_PositivityTheory_ThKH_Locpair_exists_locOm
-- name    : PositivityTheory.ThKH.Locpair.exists_locOm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:26.886967+00:00
-- url     : https://prove2.me/theorems/99677541-6394-50d5-a2da-15944b532605
-- title:
--   Locpair: exists loc Om
-- statement:
--   The Locpair construction uses the exists loc Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairRep.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairRep.lean#L95-L110

import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_2b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoxFunMemSB
import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKH.Locpair.exists_locOm (hψ : IsStd ψ) {G : Type} [Monoid G] (om : G →* Module.End ℂ ((κ → AF F) → ℂ))
    (hp : ∀ g, ∀ Φ ∈ schA F κ, om g Φ ∈ schA F κ)
    (ha : ∀ g, ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ om g ∈ (adeleClass F).adm κ)
    (hc : ∀ g, ∀ w : (κ → AF F) × (κ → AF F), atPlace v (1 : Fv F v) • w = 0 →
      ∀ Φ ∈ schA F κ, om g (schr ψ w Φ) = schr ψ w (om g Φ)) : ∃ omv, IsLocOm v om omv := by sorry
