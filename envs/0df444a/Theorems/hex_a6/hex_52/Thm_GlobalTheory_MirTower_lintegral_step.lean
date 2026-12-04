-- Prove2me | Theorems.hex_a6.hex_52.Thm_GlobalTheory_MirTower_lintegral_step
-- name    : GlobalTheory.MirTower.lintegral_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:20.377894+00:00
-- url     : https://prove2.me/theorems/a6521903-84cf-5814-a374-b039ede1b97e
-- title:
--   Mir Tower: lintegral step
-- statement:
--   The Mir Tower construction uses the lintegral step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralMulConjEqOfLintegral.lean#L191-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralMulConjEqOfLintegral.lean#L191-L250

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.MirTower
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
variable [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] (μ : Measure (GA E a)) [SFinite μ] [μ.IsMulLeftInvariant]

theorem GlobalTheory.MirTower.lintegral_step (hψ : StdPsi ψ) {m : ℕ} (hm : m + 1 < a) {𝓕 𝓕' : Set (GA E a)}
    (h𝓕 : IsFundamentalDomain (ratMirU E a (m + 1)) 𝓕 μ) (h𝓕' : IsFundamentalDomain (ratMirU E a m) 𝓕' μ)
    (w : GA E a → ℝ≥0∞) (hw : Measurable w) (hwΓ : ∀ γ ∈ mirU E a (m + 1), ∀ g, w (ratGL E a γ * g) = w g)
    (hwU : ∀ k, m < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) g, w (blkU y * g) = w g)
    {f : GA E a → ℂ} (hf : Good ψ (m + 1) f) :
    ∫⁻ g in 𝓕, ‖f g‖ₑ ^ 2 * w g ∂μ = ∫⁻ g in 𝓕', ‖colT ψ (m + 1) f g‖ₑ ^ 2 * w g ∂μ := by sorry
