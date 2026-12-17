-- Prove2me | Theorems.hex_74.hex_df.Thm_Sublemma_MO_mo_108465
-- name    : Sublemma.MO.mo_108465
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:03.992222+00:00
-- url     : https://prove2.me/theorems/74df97a9-ccb1-5f6d-b478-1ea217f7bdfd
-- title:
--   Fundamental theorem of Galois theory
-- statement:
--   # Fundamental theorem of Galois theory
--
--   Source: https://mathoverflow.net/questions/108465
--
--   The question asks for elementary proofs of the Galois correspondence between intermediate fields and
--   subgroups of the Galois group. Formalized: for a finite Galois extension L/K, the maps F ↦ Aut(L/F)
--   (`fixingSubgroup`) and H ↦ L^H (`fixedField`) are mutually inverse.
-- source:
--   https://mathoverflow.net/questions/108465

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_108465 : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L],
    (∀ F : IntermediateField K L, IntermediateField.fixedField F.fixingSubgroup = F) ∧
    (∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) := by sorry
end Sublemma.MO
