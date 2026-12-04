-- Prove2me | Theorems.hex_49.hex_76.Thm_GlobalTheory_CompanionTheory_LeviConj_sep_conj
-- name    : GlobalTheory.CompanionTheory.LeviConj.sep_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:28:21.769607+00:00
-- url     : https://prove2.me/theorems/49761280-1803-52bf-9aff-ffefc836f299
-- title:
--   Levi Conj: sep conj
-- statement:
--   The Levi Conj construction uses the sep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L403-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L403-L406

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

theorem GlobalTheory.CompanionTheory.LeviConj.sep_conj (A : Matrix (Fin n) (Fin n) E) (u : (Matrix (Fin n) (Fin n) E)ˣ) (h : A.charpoly.Separable) :
    (((u⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E) * A * u).charpoly.Separable := by sorry
