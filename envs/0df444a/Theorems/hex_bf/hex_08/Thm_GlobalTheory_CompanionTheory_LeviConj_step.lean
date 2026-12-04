-- Prove2me | Theorems.hex_bf.hex_08.Thm_GlobalTheory_CompanionTheory_LeviConj_step
-- name    : GlobalTheory.CompanionTheory.LeviConj.step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:28:11.403487+00:00
-- url     : https://prove2.me/theorems/bf08b940-adc4-51aa-9260-15830aa1b0d5
-- title:
--   Levi Conj: step
-- statement:
--   The Levi Conj construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L253-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L253-L401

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

theorem GlobalTheory.CompanionTheory.LeviConj.step (hs : ∀ x, s (s x) = x) (J : Matrix (Fin n) (Fin n) E) (hJ : cT s J = J) (hdet : J.det ≠ 0)
    (X Y : Matrix (Fin n) (Fin r) E) (xx : cT s X * J * X = 0) (yy : cT s Y * J * Y = 0)
    (xy : cT s X * J * Y = 1) (M : Matrix (Fin n) (Fin n) E) (hM : M.charpoly.Separable)
    (hMU : cT s M * J * M = J) (a : Fin r) (ha : Stab M X a) (T : Finset (Fin r))
    (hT : ∀ j ∈ T, j ≤ a ∧ Stab M Y j) :
    ∃ N N' : Matrix (Fin n) (Fin n) E, N * N' = 1 ∧ N' * N = 1 ∧ cT s N * J * N = J ∧
      (∀ i, Stab N X i ∧ Stab N' X i) ∧ (∀ j ∈ T, N * Pj Y j = Pj Y j) ∧ Stab (N' * M * N) Y a := by sorry
