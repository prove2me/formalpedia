-- Prove2me | Theorems.hex_d6.hex_6c.Thm_GlobalTheory_CompanionTheory_SatakeBound_esymmL_self
-- name    : GlobalTheory.CompanionTheory.SatakeBound.esymmL_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:17.600479+00:00
-- url     : https://prove2.me/theorems/d66cd99e-09fd-50eb-ba40-66e8e2bad7e9
-- title:
--   Satake Bound: esymm L self
-- statement:
--   The Satake Bound construction uses the esymm L self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L194-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L194-L201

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

theorem GlobalTheory.CompanionTheory.SatakeBound.esymmL_self : esymmL n n = monomial (fun _ : Fin n => (1 : ℤ)) := by sorry
