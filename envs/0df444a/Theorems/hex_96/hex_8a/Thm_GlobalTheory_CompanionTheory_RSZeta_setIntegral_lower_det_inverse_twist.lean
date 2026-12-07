-- Prove2me | Theorems.hex_96.hex_8a.Thm_GlobalTheory_CompanionTheory_RSZeta_setIntegral_lower_det_inverse_twist
-- name    : GlobalTheory.CompanionTheory.RSZeta.setIntegral_lower_det_inverse_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:21.050753+00:00
-- url     : https://prove2.me/theorems/968a98da-1d86-5239-9457-e69faba93b9b
-- title:
--   RSZeta: set Integral lower det inverse twist
-- statement:
--   The RSZeta construction uses the set Integral lower det inverse twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralFunctionalEquation.lean#L40-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralFunctionalEquation.lean#L40-L79

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_50.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralFunctionalEquation
import Theorems.hex_0d.hex_96.Thm_GlobalTheory_CompanionTheory_RSZeta_Aut_inv2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.setIntegral_lower_det_inverse_twist {μ : Measure G2} {𝓕 : Set G2} {H : G2 → ℂ}
    {Φ' : (Fin 2 → 𝔸[ℚ]) → ℂ} (c : HeckeCharacter ℚ) (hH : Aut H) (s : ℂ)
    (hm : MeasurableSet 𝓕) (hnull : μ {g | Dt g = 1} = 0)
    (hT : ∀ F : G2 → ℂ, Measurable F → LInv F → ∫ g in 𝓕, F (inv2 g) ∂μ = ∫ g in 𝓕, F g ∂μ)
    (mth : Measurable (th Φ')) (lth : LInv (th Φ')) :
    ∫ g in 𝓕 ∩ {g | Dt g < 1}, H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ (s - 1) * th Φ' (inv2 g) ∂μ =
      Zp μ 𝓕 H c⁻¹ Φ' (1 - s) := by sorry
