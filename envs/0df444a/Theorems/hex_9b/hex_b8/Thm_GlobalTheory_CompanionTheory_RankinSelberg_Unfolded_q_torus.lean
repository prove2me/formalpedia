-- Prove2me | Theorems.hex_9b.hex_b8.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_q_torus
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.q_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:40.279486+00:00
-- url     : https://prove2.me/theorems/9bb8170a-c2b2-5a3e-9885-6637a34b429f
-- title:
--   Unfolded: q torus
-- statement:
--   The Unfolded construction uses the q torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L37-L47

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.q_torus {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    (hφ : Lift k N f ω φ) (hW : ∀ t : ℝˣ, Wh φ (realEmb (dg2 t 1)) = WR k t) (t : ℝˣ) (r : GL (Fin 2) ℝ)
    (hr : r.val * r.valᵀ = 1) (hd : r.det.val = 1) :
    (fun y => Wh φ (realEmb y) * conj (Wh φ (realEmb y))) (dg2 t 1 * r) = WR k t * conj (WR k t) := by sorry
