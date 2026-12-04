-- Prove2me | Theorems.hex_4b.hex_f0.Thm_GlobalTheory_CompanionTheory_DualVectorFamily_vecsEx_of
-- name    : GlobalTheory.CompanionTheory.DualVectorFamily.vecsEx_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:41.154213+00:00
-- url     : https://prove2.me/theorems/4bf057f3-d24a-5251-95c2-b5a591e51679
-- title:
--   Dual Vector Family: vecs Ex of
-- statement:
--   The Dual Vector Family construction uses the vecs Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMulSqLe.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMulSqLe.lean#L104-L112

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_8a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMulSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualVectorFamily

theorem GlobalTheory.CompanionTheory.DualVectorFamily.vecsEx_of : RatProper → KerBasic → KerLin → CntBasic → CntPair → VecEx → VecNorm → VecInner → PtEq →
    VecsEx := by sorry
