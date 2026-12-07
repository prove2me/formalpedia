-- Prove2me | Theorems.hex_95.hex_69.Thm_GlobalTheory_CompanionTheory_RsWhittaker_wh_integrand_vadd
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.wh_integrand_vadd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:51.491482+00:00
-- url     : https://prove2.me/theorems/95695f13-ce34-5939-8288-7c50e493faba
-- title:
--   Rs Whittaker: wh integrand vadd
-- statement:
--   The Rs Whittaker construction uses the wh integrand vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L48-L54

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.wh_integrand_vadd {φ : G2 → ℂ} (hφ : LInv φ) (g : G2)
    (ξ : AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) (x : 𝔸[ℚ]) :
    φ (uni2 (ξ +ᵥ x) * g) * (adelicChar ℚ (-(ξ +ᵥ x)) : ℂ) = φ (uni2 x * g) * (adelicChar ℚ (-x) : ℂ) := by sorry
