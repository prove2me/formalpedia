-- Prove2me | Theorems.hex_cd.hex_99.Thm_GlobalTheory_CompanionTheory_RSq_phi_dg
-- name    : GlobalTheory.CompanionTheory.RSq.phi_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:48.662309+00:00
-- url     : https://prove2.me/theorems/cd997187-942a-5f20-8052-f7fd5041d950
-- title:
--   RSq: phi dg
-- statement:
--   The RSq construction uses the phi dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L261-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L261-L324

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane

theorem GlobalTheory.CompanionTheory.RSq.phi_dg (h0 : B0) {k N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} {ω : HeckeCharacter ℚ}
    {φ : G2 → ℂ} (hω : Om N χ ω) (hL : Lift k N f ω φ) {v : Pl} {ϖ : (Qv v)ˣ} (hϖ : (ϖ : Qv v) = (pOf v : ℕ))
    {P : ℚˣ} (hP : (P : ℚ) = (pOf v : ℕ)) (hN : ¬ pOf v ∣ N) {t : G2} (ht : IsLoc2 v (dg2 1 ϖ) t)
    (x : GL (Fin 2) ℝ) :
    φ (realEmb x * t) = χ ((pOf v : ℕ) : ZMod N) * φ (realEmb ((toReal (dg2 1 P))⁻¹ * x)) := by sorry
