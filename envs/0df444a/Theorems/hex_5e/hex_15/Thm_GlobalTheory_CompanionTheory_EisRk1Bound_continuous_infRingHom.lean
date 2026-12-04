-- Prove2me | Theorems.hex_5e.hex_15.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_continuous_infRingHom
-- name    : GlobalTheory.CompanionTheory.EisRk1Bound.continuous_infRingHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:47:11.041628+00:00
-- url     : https://prove2.me/theorems/5e15a7ec-7b74-5297-bc2f-6b8341d1b183
-- title:
--   Eis Rk1 Bound: continuous inf Ring Hom
-- statement:
--   The Eis Rk1 Bound construction uses the continuous inf Ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L24-L25

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1Bound.continuous_infRingHom : Continuous (infRingHom (K := K)) := by sorry
