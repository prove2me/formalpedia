-- Prove2me | Theorems.hex_b9.hex_02.Thm_GlobalTheory_CompanionTheory_Cutoff_img_top
-- name    : GlobalTheory.CompanionTheory.Cutoff.img_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:26.324932+00:00
-- url     : https://prove2.me/theorems/b902ded4-a5b7-5120-88fd-74c5bc66854f
-- title:
--   Cutoff: img top
-- statement:
--   The Cutoff construction uses the img top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MahlerBoundOfDegree.lean#L27-L29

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
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Cutoff.img_top (g : GL (Fin n) K) : img g (⊤ : Submodule K (Fin n → K)) = ⊤ := by sorry
