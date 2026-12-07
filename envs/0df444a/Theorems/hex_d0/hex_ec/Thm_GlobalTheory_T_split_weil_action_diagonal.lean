-- Prove2me | Theorems.hex_d0.hex_ec.Thm_GlobalTheory_T_split_weil_action_diagonal
-- name    : GlobalTheory.T.split_weil_action_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:09.05887+00:00
-- url     : https://prove2.me/theorems/d0ec3f2b-0b62-5f35-bab3-64a786c13398
-- title:
--   T: split weil action diagonal
-- statement:
--   The T construction uses the split weil action diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionDiagonalStatement.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionDiagonalStatement.lean#L15-L18

import Mathlib
import Definitions.hex_f5.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonal
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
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

theorem GlobalTheory.T.split_weil_action_diagonal : GL2LocalData.ForES fun F _ _ _ _ _ _ _ χ => ∀ (c₁ : Fˣ →* ℂˣ) (Φ : F × F → ℂ), IsLocallyConstant Φ → HasCompactSupport Φ →
  ∀ (a : Fˣ) (g : GL (Fin 2) F) (x : F × F),
    GL2LocalData.piS χ c₁ (dg2 a 1 * g) Φ x = ((c₁ a : ℂˣ) : ℂ) * mp a (1 / 2) * GL2LocalData.piS χ c₁ g Φ ((a : F) * x.1, x.2) := by sorry
