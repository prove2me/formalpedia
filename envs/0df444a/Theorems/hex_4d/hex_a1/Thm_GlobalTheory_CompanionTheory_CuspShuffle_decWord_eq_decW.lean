-- Prove2me | Theorems.hex_4d.hex_a1.Thm_GlobalTheory_CompanionTheory_CuspShuffle_decWord_eq_decW
-- name    : GlobalTheory.CompanionTheory.CuspShuffle.decWord_eq_decW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:32.659509+00:00
-- url     : https://prove2.me/theorems/4da1eb8d-8a32-5e56-a0c9-c048b0c2c378
-- title:
--   Cusp Shuffle: dec Word eq dec W
-- statement:
--   The Cusp Shuffle construction uses the dec Word eq dec W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentProductWordInShuffle.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentProductWordInShuffle.lean#L87-L96

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_99.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspShuffle
open Zc.Comb
variable {α β : Type*}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.CuspShuffle.decWord_eq_decW (Δ : Segment k) : Zc.Cos.decWord Δ = decW Δ := by sorry
