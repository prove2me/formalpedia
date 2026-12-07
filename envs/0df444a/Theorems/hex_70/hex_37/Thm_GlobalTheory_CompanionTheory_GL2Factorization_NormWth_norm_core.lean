-- Prove2me | Theorems.hex_70.hex_37.Thm_GlobalTheory_CompanionTheory_GL2Factorization_NormWth_norm_core
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.NormWth.norm_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:03.560404+00:00
-- url     : https://prove2.me/theorems/7037eef4-21ba-5284-ae78-4709d84b8c2a
-- title:
--   Norm Wth: norm core
-- statement:
--   The Norm Wth construction uses the norm core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealWhittakerTorusLe.lean#L19-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormRealWhittakerTorusLe.lean#L19-L88

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_07.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealWhittakerTorusLe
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.NormWth

theorem GlobalTheory.CompanionTheory.GL2Factorization.NormWth.norm_core (m : ℕ) (A B p q r u d : ℝ) (hB : B ≠ 0)
    (h00 : p * p + q * q = 1) (h11 : r * r + u * u = 1) (h01 : p * r + q * u = 0)
    (hd : d = A * B * B * (p * u - q * r)) (hpos : 0 < d) :
    ‖((d : ℝ) : ℂ) ^ ((m : ℂ) / 2) *
        (((B * u : ℝ) : ℂ) + Complex.I * ((B * r : ℝ) : ℂ)) ^ (-(m : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((A * B * q : ℝ) : ℂ) + Complex.I * ((A * B * p : ℝ) : ℂ)) /
            (((B * u : ℝ) : ℂ) + Complex.I * ((B * r : ℝ) : ℂ))))‖ =
      |A| ^ ((m : ℝ) / 2) * Real.exp (-(2 * Real.pi * |A|)) := by sorry
