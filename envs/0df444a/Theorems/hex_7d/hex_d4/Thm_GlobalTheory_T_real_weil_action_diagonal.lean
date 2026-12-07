-- Prove2me | Theorems.hex_7d.hex_d4.Thm_GlobalTheory_T_real_weil_action_diagonal
-- name    : GlobalTheory.T.real_weil_action_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:21:13.644478+00:00
-- url     : https://prove2.me/theorems/7dd40e41-48a8-5c24-b048-bc430fc37862
-- title:
--   T: real weil action diagonal
-- statement:
--   The T construction uses the real weil action diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionDiagonalStatement.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionDiagonalStatement.lean#L15-L18

import Mathlib
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonal
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fb.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonalStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.real_weil_action_diagonal : ∀ (n : ℤ) (t : ℝ) (z : ℂˣ) (a : ℝˣ), (a : ℝ) = ‖(z : ℂ)‖ ^ 2 → ∀ (g : GL (Fin 2) ℝ) (x : ℂ),
  piRc (chC n (Complex.I * t)) (dg2 a 1 * g) (PhiInf n) x =
    chC n (Complex.I * t) z * ((‖(z : ℂ)‖ : ℝ) : ℂ) * piRc (chC n (Complex.I * t)) g (PhiInf n) (x * z) := by sorry
