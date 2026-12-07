-- Prove2me | Theorems.hex_91.hex_01.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_real_decay
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.real_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:17.153931+00:00
-- url     : https://prove2.me/theorems/9101c905-13b4-5637-bbce-191b5e838754
-- title:
--   Newform Lift Decay: real decay
-- statement:
--   The Newform Lift Decay construction uses the real decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L137-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L137-L188

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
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
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
open UpperHalfPlane Asymptotics

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.real_decay {F : ℍ → ℂ} {k : ℤ} {c C₁ : ℝ} (hc : 0 < c)
    (hO : F =O[atImInfty] fun τ => Real.exp (-c * τ.im))
    (hC : ∀ τ : ℍ, ‖F τ‖ ≤ C₁ / τ.im ^ ((k : ℝ) / 2)) (M : ℕ) :
    ∃ C : ℝ, ∀ z : ℍ, 1 ≤ z.im → Real.sqrt z.im ^ k * ‖F z‖ ≤ C * (z.im⁻¹) ^ M := by sorry
