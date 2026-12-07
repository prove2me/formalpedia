-- Prove2me | Theorems.hex_61.hex_ea.Thm_GlobalTheory_CompanionTheory_WS_InnTorus_integral_indicator_valBall
-- name    : GlobalTheory.CompanionTheory.WS.InnTorus.integral_indicator_valBall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:48.915858+00:00
-- url     : https://prove2.me/theorems/61eaa355-ee55-5ddc-a785-3d4b4e633900
-- title:
--   Inn Torus: integral indicator val Ball
-- statement:
--   The Inn Torus construction uses the integral indicator val Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L59-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L59-L102

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
open GlobalTheory.CompanionTheory.WS.InnTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WS.InnTorus.integral_indicator_valBall {χ : AddChar F Circle} (hχ : IsStd χ) (m : ℤ) :
    ∫ y, (valBall F m : Set F).indicator (fun y => ((χ (-y) : Circle) : ℂ)) y ∂haarIntegers F =
      if 0 ≤ m then (residueCard F : ℂ) ^ (-m) else 0 := by sorry
