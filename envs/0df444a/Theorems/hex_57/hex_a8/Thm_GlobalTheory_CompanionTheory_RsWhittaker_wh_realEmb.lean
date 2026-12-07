-- Prove2me | Theorems.hex_57.hex_a8.Thm_GlobalTheory_CompanionTheory_RsWhittaker_wh_realEmb
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.wh_realEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:05.250892+00:00
-- url     : https://prove2.me/theorems/57a81403-64c5-5d97-a43e-92cdf6555faf
-- title:
--   Rs Whittaker: wh real Emb
-- statement:
--   The Rs Whittaker construction uses the wh real Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L193-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L193-L209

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

theorem GlobalTheory.CompanionTheory.RsWhittaker.wh_realEmb {φ : G2 → ℂ} (hL : LInv φ)
    (hZ : ∀ y ∈ integralFiniteAdeles (𝓞 ℚ) ℚ, ∀ g, φ (g * finEmb ℚ 2 (unipFin y)) = φ g) (h : GL (Fin 2) ℝ) :
    Wh φ (realEmb h) = ∫ t in (0 : ℝ)..1, φ (realEmb (unipReal t * h)) *
      Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by sorry
