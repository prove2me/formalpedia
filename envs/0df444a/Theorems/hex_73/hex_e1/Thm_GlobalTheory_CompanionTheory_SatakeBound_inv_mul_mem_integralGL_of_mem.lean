-- Prove2me | Theorems.hex_73.hex_e1.Thm_GlobalTheory_CompanionTheory_SatakeBound_inv_mul_mem_integralGL_of_mem
-- name    : GlobalTheory.CompanionTheory.SatakeBound.inv_mul_mem_integralGL_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:17.941684+00:00
-- url     : https://prove2.me/theorems/73e10a70-ddcf-5d7a-a1d9-84038839c97a
-- title:
--   Satake Bound: inv mul mem integral GL of mem
-- statement:
--   The Satake Bound construction uses the inv mul mem integral GL of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean#L50-L79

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

theorem GlobalTheory.CompanionTheory.SatakeBound.inv_mul_mem_integralGL_of_mem {x : GL (Fin n) F} (hx : x ∈ minusculeSet F n n) :
    (torusPow F n (fun _ => 1))⁻¹ * x ∈ integralGL F n := by sorry
