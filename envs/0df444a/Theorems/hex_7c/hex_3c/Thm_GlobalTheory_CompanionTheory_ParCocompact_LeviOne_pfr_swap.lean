-- Prove2me | Theorems.hex_7c.hex_3c.Thm_GlobalTheory_CompanionTheory_ParCocompact_LeviOne_pfr_swap
-- name    : GlobalTheory.CompanionTheory.ParCocompact.LeviOne.pfr_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:16.428434+00:00
-- url     : https://prove2.me/theorems/7c3c2b56-fd02-50e7-abc9-d1070665df5f
-- title:
--   Levi One: pfr swap
-- statement:
--   The Levi One construction uses the pfr swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviParabolicIntersectionClosed.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviParabolicIntersectionClosed.lean#L20-L21

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_88.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviParabolicIntersectionClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
  GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.LeviOne
variable {n r : ℕ} {R : Type} [CommRing R] {s : R →+* R} {Jm : Matrix (Fin n) (Fin n) R}
  {Xm Ym : Matrix (Fin n) (Fin r) R}

theorem GlobalTheory.CompanionTheory.ParCocompact.LeviOne.pfr_swap (hF : PFr s Jm Xm Ym) : PFr s Jm Ym Xm := by sorry
