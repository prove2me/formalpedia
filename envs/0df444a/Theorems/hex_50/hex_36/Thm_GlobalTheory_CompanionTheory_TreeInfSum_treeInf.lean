-- Prove2me | Theorems.hex_50.hex_36.Thm_GlobalTheory_CompanionTheory_TreeInfSum_treeInf
-- name    : GlobalTheory.CompanionTheory.TreeInfSum.treeInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:11.734319+00:00
-- url     : https://prove2.me/theorems/5036d492-ccac-5f3a-aac8-3b6ff8a5d216
-- title:
--   Tree Inf Sum: tree Inf
-- statement:
--   The Tree Inf Sum construction uses the tree Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasInfCharGLRankZero.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasInfCharGLRankZero.lean#L68-L74

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_74.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasInfCharGLRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TreeInfSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.TreeInfSum.treeInf : PositivityTheory.Rg.BcB.F.RS.TreeInf := by sorry
