-- Prove2me | Theorems.hex_94.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_det_trick
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.det_trick
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:56.15904+00:00
-- url     : https://prove2.me/theorems/94e99fdd-07c5-5786-b6e3-3c9676638d17
-- title:
--   Fun Alg: det trick
-- statement:
--   The Fun Alg construction uses the det trick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L60-L85

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.det_trick {B : Type} [CommRing B] (J : Ideal B) (hfg : J.FG) (c : B) (h : ∀ x ∈ J, c * x ∈ J ^ 2) :
    ∃ (u : B) (k : ℕ), (∀ x ∈ J, u * x = 0) ∧ u - c ^ k ∈ J := by sorry
