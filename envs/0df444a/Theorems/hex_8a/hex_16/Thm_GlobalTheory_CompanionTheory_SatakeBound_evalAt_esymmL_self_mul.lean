-- Prove2me | Theorems.hex_8a.hex_16.Thm_GlobalTheory_CompanionTheory_SatakeBound_evalAt_esymmL_self_mul
-- name    : GlobalTheory.CompanionTheory.SatakeBound.evalAt_esymmL_self_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:16.725385+00:00
-- url     : https://prove2.me/theorems/8a167cea-7cf8-5213-88ed-160219fdf08e
-- title:
--   Satake Bound: eval At esymm L self mul
-- statement:
--   The Satake Bound construction uses the eval At esymm L self mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L203-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L203-L209

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)

theorem GlobalTheory.CompanionTheory.SatakeBound.evalAt_esymmL_self_mul (z : Fin n → ℂˣ) :
    evalAt z (esymmL n n) * evalAt z (monomial (fun _ : Fin n => (-1 : ℤ))) = 1 := by sorry
