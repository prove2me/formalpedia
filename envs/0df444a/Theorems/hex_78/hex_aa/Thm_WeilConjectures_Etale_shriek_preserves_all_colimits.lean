-- Prove2me | Theorems.hex_78.hex_aa.Thm_WeilConjectures_Etale_shriek_preserves_all_colimits
-- name    : WeilConjectures.Etale.shriek_preserves_all_colimits
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:25.731094+00:00
-- url     : https://prove2.me/theorems/78aac3a8-0222-5f81-8cc4-d123f289d776
-- title:
--   $j_!$ preserves colimits
-- statement:
--   For an étale $j:U\to X$, extension by zero $j_!:\mathrm{Ab}(U_{\mathrm{et}})\to\mathrm{Ab}(X_{\mathrm{et}})$ preserves all colimits (it is left adjoint to $j^*$).
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 24.5 (tag 0038), p. 37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

set_option autoImplicit false
universe u v w
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriek_preserves_all_colimits
    {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    PreservesColimitsOfSize.{v, w} (shriek j) := by sorry
