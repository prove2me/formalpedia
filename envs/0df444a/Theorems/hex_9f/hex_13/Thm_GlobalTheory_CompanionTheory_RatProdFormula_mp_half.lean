-- Prove2me | Theorems.hex_9f.hex_13.Thm_GlobalTheory_CompanionTheory_RatProdFormula_mp_half
-- name    : GlobalTheory.CompanionTheory.RatProdFormula.mp_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:44.036262+00:00
-- url     : https://prove2.me/theorems/9f139206-b001-5f39-858b-259d2b41d39a
-- title:
--   Rat Prod Formula: mp half
-- statement:
--   The Rat Prod Formula construction uses the mp half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaModulusRational.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaModulusRational.lean#L52-L55

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatProdFormula

theorem GlobalTheory.CompanionTheory.RatProdFormula.mp_half (α : ℚˣ) (v : Pl) :
    mp (Ad3.R.lc v (pri α)) (1 / 2) = ((nf α v ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by sorry
