-- Prove2me | Theorems.hex_5c.hex_6e.Thm_GlobalTheory_CompanionTheory_RankinUnfold_torus
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.torus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:02.704697+00:00
-- url     : https://prove2.me/theorems/5c6e4fea-0cc1-55c7-bb70-a8dccd16225c
-- title:
--   Rankin Unfold: torus
-- statement:
--   The Rankin Unfold construction uses the torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L219-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean#L219-L274

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinUnfold.torus {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} (hS : Set0 μ 𝓕 mK 𝓓)
    {H P : G2 → ℂ} (hP : Par H P) (c : HeckeCharacter ℚ) {s : ℂ} (hs : 1 < s.re) (κ : KA) :
    ∫ a in 𝓓, (∫ x in fundamentalSet ℚ, H (uni2 x * dg2 a 1 * κ.1) ∂adeleMeasure ℚ) *
      ((c.toIdele a : ℂ) * modPow a (s - 1)) ∂ideleMeasure ℚ = Ag P c s κ.1 := by sorry
