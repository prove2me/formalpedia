-- Prove2me | Theorems.hex_6c.hex_80.Thm_GlobalTheory_EvAdm_indicator_cosetBoxV_mem_SB
-- name    : GlobalTheory.EvAdm.indicator_cosetBoxV_mem_SB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:30:14.20678+00:00
-- url     : https://prove2.me/theorems/6c80bfc7-c34c-5e29-954c-88a087b37a73
-- title:
--   Ev Adm: indicator coset Box V mem SB
-- statement:
--   The Ev Adm construction uses the indicator coset Box V mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorCosetScaledIntegralEqRestrictedProduct.lean#L18-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorCosetScaledIntegralEqRestrictedProduct.lean#L18-L57

import Mathlib
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.EvAdm
variable {F : Type} [Field F] [NumberField F] {κ : Type}

theorem GlobalTheory.EvAdm.indicator_cosetBoxV_mem_SB [Finite κ] {a : F} (ha : a ≠ 0) (r : κ → FiniteAdeleRing (𝓞 F) F)
    (v : HeightOneSpectrum (𝓞 F)) :
    Set.indicator (cosetBoxV a r v) (1 : (κ → Fv F v) → ℂ) ∈ GlobalTheory.WeilM.SB (κ → Fv F v) := by sorry
