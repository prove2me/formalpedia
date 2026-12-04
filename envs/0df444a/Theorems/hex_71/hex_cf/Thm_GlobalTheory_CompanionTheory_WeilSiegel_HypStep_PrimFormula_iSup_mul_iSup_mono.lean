-- Prove2me | Theorems.hex_71.hex_cf.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_PrimFormula_iSup_mul_iSup_mono
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.iSup_mul_iSup_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:58:50.874481+00:00
-- url     : https://prove2.me/theorems/71cf86bf-f173-57b3-8662-44134870a691
-- title:
--   Prim Formula: i Sup mul i Sup mono
-- statement:
--   The Prim Formula construction uses the i Sup mul i Sup mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean#L16-L22

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula.iSup_mul_iSup_mono {a c : ℕ → ℝ≥0∞} (ha : Monotone a) (hc : Monotone c) :
    (⨆ k, a k) * (⨆ k, c k) = ⨆ k, a k * c k := by sorry
