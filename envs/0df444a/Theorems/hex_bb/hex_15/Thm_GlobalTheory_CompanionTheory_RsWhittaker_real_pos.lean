-- Prove2me | Theorems.hex_bb.hex_15.Thm_GlobalTheory_CompanionTheory_RsWhittaker_real_pos
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.real_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:16.103302+00:00
-- url     : https://prove2.me/theorems/bb15a92e-dcec-5e0a-98c0-8deb1067435a
-- title:
--   Rs Whittaker: real pos
-- statement:
--   The Rs Whittaker construction uses the real pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L325-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L325-L329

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
variable {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}

theorem GlobalTheory.CompanionTheory.RsWhittaker.real_pos (hl : Lift k N f ω φ) (x t : ℝ) (ht : 0 < t) (z : UpperHalfPlane) (hz1 : z.re = x) (hz2 : z.im = t)
    (M : GL (Fin 2) ℝ) (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![t, x; 0, 1]) :
    φ (realEmb M) = (Real.sqrt t : ℂ) ^ (k : ℤ) * f z := by sorry
