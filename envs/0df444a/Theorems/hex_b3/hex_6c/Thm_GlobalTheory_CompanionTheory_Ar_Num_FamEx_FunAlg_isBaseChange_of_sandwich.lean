-- Prove2me | Theorems.hex_b3.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_isBaseChange_of_sandwich
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.isBaseChange_of_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:03:50.013829+00:00
-- url     : https://prove2.me/theorems/b36cdb79-70f2-5b31-82b0-a2ab3e6f04f1
-- title:
--   Fun Alg: is Base Change of sandwich
-- statement:
--   The Fun Alg construction uses the is Base Change of sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L144-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L144-L188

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
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.isBaseChange_of_sandwich [Fintype W] (L : Submodule R (W → Ω)) (c : R) (hc : (c : Ω) ≠ 0)
    (h1 : ∀ g ∈ L, ∀ a, g a ∈ R) (h2 : ∀ g : W → Ω, (∀ a, g a ∈ R) → (c : Ω) • g ∈ L) :
    IsBaseChange Ω L.subtype := by sorry
