-- Prove2me | Theorems.hex_49.hex_a0.Thm_GlobalTheory_CompanionTheory_ParCocompact_aniso_conj
-- name    : GlobalTheory.CompanionTheory.ParCocompact.aniso_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:26.085964+00:00
-- url     : https://prove2.me/theorems/49a00d7c-9fd6-5438-bbb9-115a22f0e121
-- title:
--   Par Cocompact: aniso conj
-- statement:
--   The Par Cocompact construction uses the aniso conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMinimalIdeleHermitianBound.lean#L87-L114

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_86.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
variable {R : Type} [CommRing R] {s : R →+* R} {n r : ℕ} {Jm : Matrix (Fin n) (Fin n) R}
  {Xm Ym : Matrix (Fin n) (Fin r) R} {M N : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.CompanionTheory.ParCocompact.aniso_conj (hF : PFr s Jm Xm Ym) (hU : cT s M * Jm * M = Jm) (hUN : cT s N * Jm * N = Jm) (hMN : M * N = 1)
    (hNM : N * M = 1) {d d' : Fin r → R} (hX : M * Xm = Xm * diagonal d) (hY : M * Ym = Ym * diagonal d')
    (P : Matrix (Fin n) (Fin n) R) (hPe : P = 1 - Xm * (cT s Ym * Jm) - Ym * (cT s Xm * Jm)) :
    cT s N * (cT s P * Jm * P) * N = cT s P * Jm * P := by sorry
