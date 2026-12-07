-- Prove2me | Theorems.hex_c9.hex_d7.Thm_GlobalTheory_CompanionTheory_RsWhittaker_infiniteTrace_eq
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.infiniteTrace_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:37.86457+00:00
-- url     : https://prove2.me/theorems/c9d7c45d-c0da-5b9b-aa04-3946b829a338
-- title:
--   Rs Whittaker: infinite Trace eq
-- statement:
--   The Rs Whittaker construction uses the infinite Trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L140-L143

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

theorem GlobalTheory.CompanionTheory.RsWhittaker.infiniteTrace_eq (x : InfiniteAdeleRing ℚ) : infiniteTrace ℚ x = RationalIdeles.realEquiv x := by sorry
