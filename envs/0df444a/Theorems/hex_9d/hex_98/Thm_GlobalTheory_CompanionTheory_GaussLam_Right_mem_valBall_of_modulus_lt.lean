-- Prove2me | Theorems.hex_9d.hex_98.Thm_GlobalTheory_CompanionTheory_GaussLam_Right_mem_valBall_of_modulus_lt
-- name    : GlobalTheory.CompanionTheory.GaussLam.Right.mem_valBall_of_modulus_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:52.18566+00:00
-- url     : https://prove2.me/theorems/9d988eb3-9fb9-5fd2-9fcc-0902d37b2268
-- title:
--   Right: mem val Ball of modulus lt
-- statement:
--   The Right construction uses the mem val Ball of modulus lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L20-L27

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
open Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Right
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
omit [ValuativeRel E]

theorem GlobalTheory.CompanionTheory.GaussLam.Right.mem_valBall_of_modulus_lt {d : F} {n : ℤ} (h : modulus d < (residueCard F : ℝ≥0) ^ (-n)) :
    d ∈ valBall F n := by sorry
