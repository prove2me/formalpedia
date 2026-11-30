-- Prove2me | Theorems.hex_c0.hex_a6.Thm_GlobalTheory_CompanionTheory_ExteriorBase_exists_baseChange_equiv
-- name    : GlobalTheory.CompanionTheory.ExteriorBase.exists_baseChange_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:51:28.238889+00:00
-- url     : https://prove2.me/theorems/c0a641d0-4ffa-44f6-be2c-a195209bdcbb
-- title:
--   Exterior Base: exists base Change equiv
-- statement:
--   The Exterior Base construction uses the exists base Change equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBaseChangeEquiv.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBaseChangeEquiv.lean#L8-L16

import Mathlib
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_16.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBaseChangeEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExteriorBase

theorem GlobalTheory.CompanionTheory.ExteriorBase.exists_baseChange_equiv (A R M : Type) [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] (a : ℕ) :
    ∃ e : R ⊗[A] (⋀[A]^a M) ≃ₗ[R] ⋀[R]^a (R ⊗[A] M), ∀ (r : R) (m : Fin a → M),
      e (r ⊗ₜ exteriorPower.ιMulti A a m) =
        r • exteriorPower.ιMulti R a (fun k => (1 : R) ⊗ₜ[A] m k) := by sorry
