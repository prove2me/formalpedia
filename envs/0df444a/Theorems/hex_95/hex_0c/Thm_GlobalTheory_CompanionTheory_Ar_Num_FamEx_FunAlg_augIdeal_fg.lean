-- Prove2me | Theorems.hex_95.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_augIdeal_fg
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.augIdeal_fg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:48.316335+00:00
-- url     : https://prove2.me/theorems/950cb721-85ff-52dd-ae63-f0c944dd7235
-- title:
--   Fun Alg: aug Ideal fg
-- statement:
--   The Fun Alg construction uses the aug Ideal fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L28-L58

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

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.augIdeal_fg {A : Subalgebra R (T → R)} (hA : IsHopfOrder A) : (augIdeal A).FG := by sorry
