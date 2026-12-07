-- Prove2me | Theorems.hex_8a.hex_bd.Thm_GlobalTheory_CompanionTheory_RSUnfold_cut
-- name    : GlobalTheory.CompanionTheory.RSUnfold.cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:05.940053+00:00
-- url     : https://prove2.me/theorems/8abdae36-4f9a-53e5-94bd-48588094600d
-- title:
--   RSUnfold: cut
-- statement:
--   The RSUnfold construction uses the cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L298-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L298-L335

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.cut {𝓓 : Set Jd} (hD : MeasurableSet 𝓓) (hu : ∀ a : Jd, ∃! α : ℚˣ, pri α * a ∈ 𝓓)
    {F : G2 → ℝ≥0∞} (hF : Measurable F) (z : Jd) (κ : KA) :
    ∫⁻ a, ∫⁻ x, F (pt x a z κ.1) * wt a ∂adeleMeasure ℚ ∂ideleMeasure ℚ =
      ∫⁻ a in 𝓓, ∫⁻ x in fundamentalSet ℚ,
        (∑' α : ℚˣ, ∑' b : ℚ, F (dia2 (pp α b) * pt x a z κ.1)) * wt a ∂adeleMeasure ℚ ∂ideleMeasure ℚ := by sorry
