-- Prove2me | Theorems.hex_7d.hex_76.Thm_GlobalTheory_CompanionTheory_StdChart_tStd
-- name    : GlobalTheory.CompanionTheory.StdChart.tStd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:16:37.800738+00:00
-- url     : https://prove2.me/theorems/7d761f4b-3e3d-511f-aeae-ebb5035c160d
-- title:
--   Std Chart: t Std
-- statement:
--   The Std Chart construction uses the t Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionExists.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionExists.lean#L21-L27

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Definitions.hex_5a.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart

theorem GlobalTheory.CompanionTheory.StdChart.tStd : TStd := by sorry
