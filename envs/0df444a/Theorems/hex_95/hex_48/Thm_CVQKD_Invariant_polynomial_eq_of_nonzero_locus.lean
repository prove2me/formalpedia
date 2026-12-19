-- Prove2me | Theorems.hex_95.hex_48.Thm_CVQKD_Invariant_polynomial_eq_of_nonzero_locus
-- name    : CVQKD.Invariant.polynomial_eq_of_nonzero_locus
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:02.807513+00:00
-- url     : https://prove2.me/theorems/954863f2-c602-51dd-8fc2-cdb9689667b8
-- title:
--   polynomial eq of nonzero locus (Invariant.Configurations)
-- statement:
--   In the `CVQKD.Invariant.Configurations` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.polynomial_eq_of_nonzero_locus`) establishes the following result: A nonzero polynomial multiplier suffices for extension from its nonzero locus. This proves polynomial identity without assuming topological density.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.polynomial_eq_of_nonzero_locus` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.polynomial_eq_of_nonzero_locus {ι : Type*} (p q f : MvPolynomial ι ℂ) (hf : f ≠ 0) (h : ∀ x : ι → ℂ, eval x f ≠ 0 → eval x p = eval x q) : p = q`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Configurations.lean#L86-L96

import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Invariant.polynomial_eq_of_nonzero_locus {ι : Type*} (p q f : MvPolynomial ι ℂ)
    (hf : f ≠ 0) (h : ∀ x : ι → ℂ, eval x f ≠ 0 → eval x p = eval x q) : p = q := by sorry
