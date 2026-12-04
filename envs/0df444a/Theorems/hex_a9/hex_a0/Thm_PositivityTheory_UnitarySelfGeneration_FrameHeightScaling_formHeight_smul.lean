-- Prove2me | Theorems.hex_a9.hex_a0.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_formHeight_smul
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.formHeight_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:20.584123+00:00
-- url     : https://prove2.me/theorems/a9a03a23-28c1-5fe8-a776-a260febc50ba
-- title:
--   Frame Height Scaling: form Height smul
-- statement:
--   The Frame Height Scaling construction uses the form Height smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L42-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L42-L64

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.formHeight_smul {F : Type} [Field F] [NumberField F] {B N n δ : ℕ} (hN : 0 < N)
    (w : Matrix (Fin N) (Fin n) F) {A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ σ, (A σ).det ≠ 0)
    {f : MvPolynomial (Fin B × Fin N) F} (hf : f ≠ 0) (ha : IsMultiHomogeneous (fun _ => δ) f) (r : ℝ) :
    formHeight δ w (fun σ => ((Real.exp r : ℝ) : ℂ) • A σ) f = formHeight δ w A f + B * δ * r := by sorry
