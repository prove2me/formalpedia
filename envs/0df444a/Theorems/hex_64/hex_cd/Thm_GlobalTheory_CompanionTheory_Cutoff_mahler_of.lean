-- Prove2me | Theorems.hex_64.hex_cd.Thm_GlobalTheory_CompanionTheory_Cutoff_mahler_of
-- name    : GlobalTheory.CompanionTheory.Cutoff.mahler_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:26.680567+00:00
-- url     : https://prove2.me/theorems/64cd9fc1-d801-5ecf-b79b-8dd9980b70a9
-- title:
--   Cutoff: mahler of
-- statement:
--   The Cutoff construction uses the mahler of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L54-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L54-L91

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cutoff

theorem GlobalTheory.CompanionTheory.Cutoff.mahler_of : DegBdd → DegRat → MahlerC → Mahler := by sorry
