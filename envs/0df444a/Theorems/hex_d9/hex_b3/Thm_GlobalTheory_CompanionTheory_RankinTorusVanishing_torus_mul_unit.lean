-- Prove2me | Theorems.hex_d9.hex_b3.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_torus_mul_unit
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:29.453596+00:00
-- url     : https://prove2.me/theorems/d9b37bdb-a363-5658-b301-b9ff8e85c846
-- title:
--   Rankin Torus Vanishing: torus mul unit
-- statement:
--   The Rankin Torus Vanishing construction uses the torus mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L84-L88

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} {lam : ℂ} {W : GL (Fin 2) F → ℂ}

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_mul_unit (hT : TypeT lam W) (a : Fˣ) {u : Fˣ} (hu : ord (u : F) = 0) :
    W (dg2 (a * u) 1) = W (dg2 a 1) := by sorry
