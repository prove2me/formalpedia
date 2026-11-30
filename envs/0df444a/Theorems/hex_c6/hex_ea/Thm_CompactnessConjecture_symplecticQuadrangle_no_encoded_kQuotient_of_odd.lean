-- Prove2me | Theorems.hex_c6.hex_ea.Thm_CompactnessConjecture_symplecticQuadrangle_no_encoded_kQuotient_of_odd
-- name    : CompactnessConjecture.symplecticQuadrangle_no_encoded_kQuotient_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:37.975989+00:00
-- url     : https://prove2.me/theorems/c6ead8e5-adad-4714-8a1b-4f56cde0deda
-- title:
--   CompactnessConjecture.symplecticQuadrangle_no_encoded_kQuotient_of_odd
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open SimpleGraph
variable (K : Type*) [Field K]

theorem CompactnessConjecture.symplecticQuadrangle_no_encoded_kQuotient_of_odd
    (htwo : (2 : K) ≠ 0)
    {f : KVertex → KVertex} (hf : KAdmissible f) :
    (encodeFiniteGraph (quotientGraph kTemplate f)).graph.Free
      (symplecticQuadrangle K) := by sorry
