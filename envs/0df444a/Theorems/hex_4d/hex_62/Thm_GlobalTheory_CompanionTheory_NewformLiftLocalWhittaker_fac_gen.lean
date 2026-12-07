-- Prove2me | Theorems.hex_4d.hex_62.Thm_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_fac_gen
-- name    : GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.fac_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:26.86358+00:00
-- url     : https://prove2.me/theorems/4d62b7fc-384c-5ce9-bba6-56d3c0d14547
-- title:
--   Newform Lift Local Whittaker: fac gen
-- statement:
--   The Newform Lift Local Whittaker construction uses the fac gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L261-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L261-L278

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.fac_gen (hB : B0) {φ : G2 → ℂ} {ω : HeckeCharacter ℚ}
    (hW : ∀ x g, Wh φ (uni2 x * g) = (adelicChar ℚ x : ℂ) * Wh φ g)
    (hZ : ∀ (z : Jd) g, Wh φ (dg2 z z * g) = (ω.toIdele z : ℂ) * Wh φ g)
    {v : Pl} (P : (GL (Fin 2) (Qv v) → ℂ) → Prop) {W₂ : GL (Fin 2) (Qv v) → ℂ} (hone : W₂ 1 = 1)
    (hlaw : Law (localAdelicChar ℚ v) (localChar ω v) W₂)
    (hsub : ∀ A c, P A → P (fun y => A y - c * W₂ y))
    (huniq : ∀ D, Law (localAdelicChar ℚ v) (localChar ω v) D → P D → D 1 = 0 → D = 0)
    (hPA : ∀ hh : GL (Fin 2) (Qv v) → G2, (∀ x, IsLoc2 v x (hh x)) → ∀ g, P (fun y => Wh φ (g * hh y))) :
    ∀ g, finAt v g = 1 → ∀ x h, IsLoc2 v x h → Wh φ (g * h) = Wh φ g * W₂ x := by sorry
