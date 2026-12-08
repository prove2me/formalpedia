-- Prove2me | Theorems.hex_9d.hex_60.Thm_GlobalTheory_CompanionTheory_FinActS_finH_one
-- name    : GlobalTheory.CompanionTheory.FinActS.finH_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:02:32.385267+00:00
-- url     : https://prove2.me/theorems/9d6002b5-2a56-5a72-9609-b9193fab3af3
-- title:
--   Fin Act S: fin H one
-- statement:
--   The Fin Act S construction uses the fin H one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexNeZeroOfOpen.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexNeZeroOfOpen.lean#L37-L38

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_50.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductEmbeddingsStatement
import Definitions.hex_c1.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SlotEmbeddingsExistStatement
import Definitions.hex_7a.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTestFunctionProductStatement
import Definitions.hex_4f.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SlotLevelSubgroupsExistStatement
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductIntegralStatement
import Definitions.hex_e3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActS
attribute [local instance] borelG borelF borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.FinActS.finH_one : finH (1 : Hf E a b) = 1 := by sorry
