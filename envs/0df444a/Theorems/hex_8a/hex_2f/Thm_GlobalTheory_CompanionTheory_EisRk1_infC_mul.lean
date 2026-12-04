-- Prove2me | Theorems.hex_8a.hex_2f.Thm_GlobalTheory_CompanionTheory_EisRk1_infC_mul
-- name    : GlobalTheory.CompanionTheory.EisRk1.infC_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:46:51.552753+00:00
-- url     : https://prove2.me/theorems/8a2feaed-4302-515b-8cde-28b66ce1d8a2
-- title:
--   Eis Rk1: inf C mul
-- statement:
--   The Eis Rk1 construction uses the inf C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormInfCModuleSectionMul.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeNormInfCModuleSectionMul.lean#L22-L23

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
  GroundTheory.Automorphic.GodementSection IdeleGroup
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1.infC_mul (a b : 𝔸[K]) : infC (a * b) = infC a * infC b := by sorry
