-- Prove2me | Theorems.hex_bc.hex_90.Thm_GlobalTheory_CompanionTheory_GaussLam_continuous_norm_quadExt
-- name    : GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:49.329866+00:00
-- url     : https://prove2.me/theorems/bc90668d-e25f-559e-a509-396cf4c469f2
-- title:
--   Gauss Lam: continuous norm quad Ext
-- statement:
--   The Gauss Lam construction uses the continuous norm quad Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousAlgebraNorm.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousAlgebraNorm.lean#L8-L10

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_94.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNorm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam

theorem GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (Algebra.norm F : E → F) := by sorry
