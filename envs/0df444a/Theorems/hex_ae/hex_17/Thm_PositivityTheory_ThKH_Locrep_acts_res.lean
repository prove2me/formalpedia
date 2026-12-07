-- Prove2me | Theorems.hex_ae.hex_17.Thm_PositivityTheory_ThKH_Locrep_acts_res
-- name    : PositivityTheory.ThKH.Locrep.acts_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:36.512694+00:00
-- url     : https://prove2.me/theorems/ae17d393-d193-537b-b351-103eeee8ceed
-- title:
--   Locrep: acts res
-- statement:
--   The Locrep construction uses the acts res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocrepAd.lean#L271-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocrepAd.lean#L271-L304

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F : Type} [Field F] [NumberField F] {κ : Type} (v : Pl F)
variable [Fintype κ]
variable {ψ : AddChar (AF F) ℂ} {T : Module.End ℂ ((κ → AF F) → ℂ)}

theorem PositivityTheory.ThKH.Locrep.acts_res (h1 : Continuous ψ) (h2 : ψ ≠ 1) (h3 : ∀ a : F, ψ (algebraMap F (AF F) a) = 1)
    (hp : ∀ Φ ∈ schA F κ, T Φ ∈ schA F κ) (ha : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ)
    (hc : ∀ w : (κ → AF F) × (κ → AF F), evA κ v w.1 = 0 → evA κ v w.2 = 0 →
      ∀ Φ ∈ schA F κ, T (schr ψ w Φ) = schr ψ w (T Φ))
    {r₀ : (κ → AF F) → ℂ} {x₀ : κ → AF F} (h₁ : r₀ x₀ = 1) {φ : (κ → Fv F v) → ℂ} (hφ : φ ∈ SB _)
    (h₀ : Rest (evFin F v) φ r₀) : Acts (evFin F v) T φ (res v x₀ (T (tens (evFin F v) φ r₀))) := by sorry
