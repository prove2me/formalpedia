-- Prove2me | Theorems.hex_8b.hex_9f.Thm_GlobalTheory_CompanionTheory_PfCompl_mk_eq_of_comp_eq
-- name    : GlobalTheory.CompanionTheory.PfCompl.mk_eq_of_comp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:53.604606+00:00
-- url     : https://prove2.me/theorems/8b9f5990-5841-5ff4-b0ed-2d8605cf480a
-- title:
--   Pf Compl: mk eq of comp eq
-- statement:
--   The Pf Compl construction uses the mk eq of comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L41-L49

import Mathlib
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl
open Ideal
variable {B T T₁ : Type*} [CommRing B] [CommRing T] [CommRing T₁]

theorem GlobalTheory.CompanionTheory.PfCompl.mk_eq_of_comp_eq (π : B) (g : B →+* T) (x : B →+* T₁) (ψ : T →+* T₁)
    (hψ : ψ.comp g = x) (M : ℕ) (y : T) (b : B) (hy : y - g b ∈ span {g π ^ M}) :
    Ideal.Quotient.mk ((span {x π}) ^ M) (ψ y) = Ideal.Quotient.mk _ (x b) := by sorry
