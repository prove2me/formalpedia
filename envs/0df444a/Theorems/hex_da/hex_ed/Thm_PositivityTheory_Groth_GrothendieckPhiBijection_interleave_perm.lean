-- Prove2me | Theorems.hex_da.hex_ed.Thm_PositivityTheory_Groth_GrothendieckPhiBijection_interleave_perm
-- name    : PositivityTheory.Groth.GrothendieckPhiBijection.interleave_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:04.50762+00:00
-- url     : https://prove2.me/theorems/daed0285-e841-5091-874d-1fd23ac87e92
-- title:
--   Grothendieck Phi Bijection: interleave perm
-- statement:
--   The Grothendieck Phi Bijection construction uses the interleave perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PhiZAux.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/PhiZAux.lean#L18-L22

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_71.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjectiveStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_b5.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PhiZAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.GrothendieckPhiBijection

theorem PositivityTheory.Groth.GrothendieckPhiBijection.interleave_perm {T : Type*} {u v w : List T} (h : Zc.Comb.Interleave u v w) : w.Perm (u ++ v) := by sorry
