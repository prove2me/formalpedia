-- Prove2me | Theorems.hex_af.hex_b0.Thm_GlobalTheory_CompanionTheory_Size_logSizeM_mul
-- name    : GlobalTheory.CompanionTheory.Size.logSizeM_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:19:22.487629+00:00
-- url     : https://prove2.me/theorems/afb00c59-f1d7-5ec5-814c-910d32802fd8
-- title:
--   Size: log Size M mul
-- statement:
--   The Size construction uses the log Size M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeBasicOfConjPlaces.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeBasicOfConjPlaces.lean#L88-L112

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Size.logSizeM_mul (hS : SzFin) (A B : Matrix (Fin n) (Fin n) (Ad E)) :
    logSizeM (A * B) ≤ logSizeM A + logSizeM B +
      Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) ^ 2) := by sorry
