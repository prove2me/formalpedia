-- Prove2me | Theorems.hex_93.hex_ba.Thm_GlobalTheory_CompanionTheory_ParCocompact_mul_eq_mul_diagonal_of_comm
-- name    : GlobalTheory.CompanionTheory.ParCocompact.mul_eq_mul_diagonal_of_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:27.796634+00:00
-- url     : https://prove2.me/theorems/93bacd5a-8176-5c9d-a237-e9a70cfe19f2
-- title:
--   Par Cocompact: mul eq mul diagonal of comm
-- statement:
--   The Par Cocompact construction uses the mul eq mul diagonal of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLeviMinimalOfCommutesProjections.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLeviMinimalOfCommutesProjections.lean#L12-L24

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_41.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact

theorem GlobalTheory.CompanionTheory.ParCocompact.mul_eq_mul_diagonal_of_comm {R : Type} [CommRing R] {n r : ℕ} {G : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin n) (Fin r) R} {L : Matrix (Fin r) (Fin n) R} (hL : L * C = 1)
    (hc : ∀ i, G * Matrix.vecMulVec (fun k => C k i) (L i) = Matrix.vecMulVec (fun k => C k i) (L i) * G) :
    G * C = C * Matrix.diagonal (fun i => (L * (G * C)) i i) := by sorry
