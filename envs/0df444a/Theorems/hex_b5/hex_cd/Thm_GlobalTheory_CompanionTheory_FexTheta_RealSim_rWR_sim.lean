-- Prove2me | Theorems.hex_b5.hex_cd.Thm_GlobalTheory_CompanionTheory_FexTheta_RealSim_rWR_sim
-- name    : GlobalTheory.CompanionTheory.FexTheta.RealSim.rWR_sim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:03.101615+00:00
-- url     : https://prove2.me/theorems/b5cd7109-6ecb-541a-b5c7-585748b1396d
-- title:
--   Real Sim: r WR sim
-- statement:
--   The Real Sim construction uses the r WR sim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionDiagonal.lean#L44-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionDiagonal.lean#L44-L123

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_07.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacter
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.RealSim

theorem GlobalTheory.CompanionTheory.FexTheta.RealSim.rWR_sim (n : ℤ) {z : ℂ} (hz : z ≠ 0) {r a : ℝ} (hr : r = ‖z‖) (ha : a = r ^ 2)
    (A B C d s : ℝ) (x : ℂ) :
    rWR A (a * B) (C / a) d (fun y => PhiInf n (y * ((r * s : ℝ) : ℂ))) x =
      (z / (r : ℂ)) ^ n * rWR A B C d (fun y => PhiInf n (y * (s : ℂ))) (x * z) := by sorry
