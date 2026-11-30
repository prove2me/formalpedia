-- Prove2me | Theorems.hex_94.hex_8b.Thm_GlobalTheory_CompanionTheory_CharpolyConj_pow_mulVec_eq
-- name    : GlobalTheory.CompanionTheory.CharpolyConj.pow_mulVec_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:38.119071+00:00
-- url     : https://prove2.me/theorems/948b70e2-b2f9-4da5-ace0-840de772dbfa
-- title:
--   Charpoly Conj: pow mul Vec eq
-- statement:
--   The Charpoly Conj construction uses the pow mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetTraceFourthProperty.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetTraceFourthProperty.lean#L14-L26

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_03.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparable
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.LeviDesc.Krylov
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharpolyConj

theorem GlobalTheory.CompanionTheory.CharpolyConj.pow_mulVec_eq {F : Type} [CommRing F] [Nontrivial F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) :
    Matrix.mulVec (y ^ r) e = ∑ l : Fin r, (-y.charpoly.coeff l) • Matrix.mulVec (y ^ (l : ℕ)) e := by sorry
