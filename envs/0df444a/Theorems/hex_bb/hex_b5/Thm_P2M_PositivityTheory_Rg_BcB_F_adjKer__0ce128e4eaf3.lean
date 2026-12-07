-- Prove2me | Theorems.hex_bb.hex_b5.Thm_P2M_PositivityTheory_Rg_BcB_F_adjKer__0ce128e4eaf3
-- name    : P2M_PositivityTheory_Rg_BcB_F_adjKer__0ce128e4eaf3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:33.318568+00:00
-- url     : https://prove2.me/theorems/bbb553b2-6133-522b-9378-a90b00683561
-- title:
--   P2 M Positivity Theory Rg Bc B F adj Ker  0ce128e4eaf3: P2 M Positivity Theory Rg Bc B F adj Ker  0ce128e4eaf3
-- statement:
--   The P2 M Positivity Theory Rg Bc B F adj Ker  0ce128e4eaf3 construction uses the P2 M Positivity Theory Rg Bc B F adj Ker  0ce128e4eaf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/SelfAdj.lean#L99-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/SelfAdj.lean#L99-L116

import Definitions.hex_ca.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelDecomposition
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdjKer0
import Definitions.hex_44.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_SelfAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG

theorem P2M_PositivityTheory_Rg_BcB_F_adjKer__0ce128e4eaf3 : AdjKer0 := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«adjKer₀» := P2M_PositivityTheory_Rg_BcB_F_adjKer__0ce128e4eaf3
