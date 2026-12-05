-- Prove2me | Theorems.hex_5f.hex_63.Thm_WeilConjectures_Etale_nontrivial_Gamma_of_nonempty
-- name    : WeilConjectures.Etale.nontrivial_Gamma_of_nonempty
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:02.168165+00:00
-- url     : https://prove2.me/theorems/5f63ec88-52cb-5a71-9c02-ceb428f37042
-- title:
--   Global sections of a nonempty scheme form a nonzero ring
-- statement:
--   For a nonempty scheme $V$, the ring $\Gamma(V,\mathcal O_V)$ is nontrivial.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem WeilConjectures.Etale.nontrivial_Gamma_of_nonempty (V : Scheme.{0}) [Nonempty V] : Nontrivial Γ(V, ⊤) := by sorry
