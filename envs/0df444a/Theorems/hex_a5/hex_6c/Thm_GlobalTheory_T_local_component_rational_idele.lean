-- Prove2me | Theorems.hex_a5.hex_6c.Thm_GlobalTheory_T_local_component_rational_idele
-- name    : GlobalTheory.T.local_component_rational_idele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:30.069564+00:00
-- url     : https://prove2.me/theorems/a56c6749-aff5-5fa3-8798-a93fcf138f2c
-- title:
--   T: local component rational idele
-- statement:
--   The T construction uses the local component rational idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComponentRationalIdeleStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComponentRationalIdeleStatement.lean#L15-L16

import Mathlib
import Definitions.hex_d1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdele
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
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

theorem GlobalTheory.T.local_component_rational_idele : ∀ (v : Pl) (α : ℚˣ), ((Ad3.R.lc v (pri α) : (Qv v)ˣ) : Qv v) = (((α : ℚˣ) : ℚ) : Qv v) := by sorry
