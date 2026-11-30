-- Prove2me | Theorems.hex_7f.hex_27.Thm_OMA_S_tarski_finite_basis_semigroups_main
-- name    : OMA.S_tarski_finite_basis_semigroups.main
-- status  : Open
-- author  : @abelczupor
-- created : 2026-11-28T02:45:58.525428+00:00
-- url     : https://prove2.me/theorems/7f27018f-bf0d-5d81-9272-f76a672d2699
-- title:
--   Undecidability of the finite identity basis problem for finite semigroups
-- statement:
--   There is no partial recursive Boolean procedure on multiplication tables that halts on every valid nonempty finite semigroup table and returns true exactly when the semigroup has a finite identity basis. The procedure need not halt on invalid tables.
-- source:
--   https://github.com/AbelCz/finite-semigroup-identity-bases/blob/7c82c1b3b40d0fa5c5444b6ac6e90c887159953e/TarskiFiniteBasis.lean

import Definitions.hex_fa.hex_1c.Def_abel_czupor_tarski_finite_basis_interface

namespace OMA.S_tarski_finite_basis_semigroups

theorem main :
    ¬ ∃ p : Table →. Bool, Partrec p ∧
      ∀ T, IsSemigroupTable T → ∃ b ∈ p T, (b = true ↔ FinitelyBased T) := by
  sorry

end OMA.S_tarski_finite_basis_semigroups
