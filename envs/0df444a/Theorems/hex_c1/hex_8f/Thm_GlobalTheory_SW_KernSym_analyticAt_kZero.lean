-- Prove2me | Theorems.hex_c1.hex_8f.Thm_GlobalTheory_SW_KernSym_analyticAt_kZero
-- name    : GlobalTheory.SW.KernSym.analyticAt_kZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:33.358768+00:00
-- url     : https://prove2.me/theorems/c18f9fdb-e460-4abe-bc5c-ca289c80adf7
-- title:
--   Kern Sym: analytic At k Zero
-- statement:
--   The Kern Sym construction uses the analytic At k Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L211-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L211-L225

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.SW.KernSym.analyticAt_kZero (x₁ x₂ : Frame X.Ψ r) (p : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ)) :
    AnalyticAt ℂ (fun p : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) =>
      kZero X idx x₁ x₂ p.1 p.2) p := by sorry
