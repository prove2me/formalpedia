-- Prove2me | Theorems.hex_d4.hex_61.Thm_GlobalTheory_CompanionTheory_LeviConj_stab_iff
-- name    : GlobalTheory.CompanionTheory.LeviConj.stab_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:28:52.498695+00:00
-- url     : https://prove2.me/theorems/d4618d9b-252c-59b7-b59e-713ce6437ecc
-- title:
--   Levi Conj: stab iff
-- statement:
--   The Levi Conj construction uses the stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L202-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L202-L228

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] (s : E →+* E) {n r : ℕ}

theorem GlobalTheory.CompanionTheory.LeviConj.stab_iff (A : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin r) E) (j : Fin r) :
    (∀ l : Fin r, l ≤ j → ∃ b : Fin r → E, A *ᵥ (fun a => X a l) = X *ᵥ b ∧ ∀ m : Fin r, j < m → b m = 0)
      ↔ Stab A X j := by sorry
