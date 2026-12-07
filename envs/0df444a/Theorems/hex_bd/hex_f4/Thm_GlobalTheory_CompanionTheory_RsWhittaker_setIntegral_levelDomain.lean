-- Prove2me | Theorems.hex_bd.hex_f4.Thm_GlobalTheory_CompanionTheory_RsWhittaker_setIntegral_levelDomain
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.setIntegral_levelDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:13.260208+00:00
-- url     : https://prove2.me/theorems/bdf4a529-bcd3-5d81-8370-85c8047b1efa
-- title:
--   Rs Whittaker: set Integral level Domain
-- statement:
--   The Rs Whittaker construction uses the set Integral level Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L160-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L160-L183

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

theorem GlobalTheory.CompanionTheory.RsWhittaker.setIntegral_levelDomain (G : ℝ → ℂ) :
    ∫ x in levelDomain 1, G (RationalIdeles.realEquiv x.1) ∂adeleMeasure ℚ =
      levelConstant 1 • ∫ t in (0 : ℝ)..1, G t := by sorry
