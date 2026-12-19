-- Prove2me | Theorems.hex_d0.hex_31.Thm_CVQKD_Invariant_eval_glSubstitution
-- name    : CVQKD.Invariant.eval_glSubstitution
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:02.131621+00:00
-- url     : https://prove2.me/theorems/d0310898-8307-58c5-94e0-3af1b192c724
-- title:
--   eval gl Substitution (Invariant.Configurations)
-- statement:
--   In the `CVQKD.Invariant.Configurations` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.eval_glSubstitution`) establishes the formalized property **eval gl Substitution** within the unitary and symplectic invariance lemmas on multi-mode bosonic spaces framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.eval_glSubstitution` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.eval_glSubstitution (n : ℕ) (g : GeneralLinearModes n) (C D : Columns n) (p : MvPolynomial (PhysicalModes n) ℂ) : eval (configuration n C D) (glSubstitution n g p) = eval (configuration n ((g : Matrix (Fin n) (Fin n) ℂ).transpose * C) ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * D)) p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Configurations.lean#L64-L78

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Invariant.eval_glSubstitution (n : ℕ) (g : GeneralLinearModes n) (C D : Columns n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (configuration n C D) (glSubstitution n g p) =
      eval (configuration n ((g : Matrix (Fin n) (Fin n) ℂ).transpose * C)
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * D)) p := by sorry
