-- Prove2me | Theorems.hex_c4.hex_8f.Thm_GlobalTheory_T_field_weil_action_diagonal
-- name    : GlobalTheory.T.field_weil_action_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:22.753981+00:00
-- url     : https://prove2.me/theorems/c48fc436-b861-5802-9c19-e9a807502898
-- title:
--   T: field weil action diagonal
-- statement:
--   The T construction uses the field weil action diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilActionDiagonalStatement.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilActionDiagonalStatement.lean#L15-L18

import Mathlib
import Definitions.hex_cd.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionDiagonal
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_12.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionDiagonalStatement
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

theorem GlobalTheory.T.field_weil_action_diagonal : GL2LocalData.ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (c : Eˣ →* ℂˣ), ∀ Φ ∈ GL2LocalData.SBc F E c, ∀ (t : Eˣ) (a : Fˣ),
  (a : F) = Algebra.norm F (t : E) → ∀ (g : GL (Fin 2) F) (x : E),
    GL2LocalData.piE E χ σ η c (dg2 a 1 * g) Φ x = ((c t : ℂˣ) : ℂ) * mp a (1 / 2) * GL2LocalData.piE E χ σ η c g Φ (x * t) := by sorry
