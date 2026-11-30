-- Prove2me | Theorems.hex_9f.hex_22.Thm_GlobalTheory_CompanionTheory_RgEisTF_zSplit
-- name    : GlobalTheory.CompanionTheory.RgEisTF.zSplit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:55.768759+00:00
-- url     : https://prove2.me/theorems/9f2298b2-383b-5ed1-ba67-9350f8d153f0
-- title:
--   Rg Eis TF: z Split
-- statement:
--   The Rg Eis TF construction uses the z Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandTensor.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandTensor.lean#L45-L62

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup

theorem GlobalTheory.CompanionTheory.RgEisTF.zSplit : ZSplit := by sorry
