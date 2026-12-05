-- Prove2me | Theorems.hex_c9.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_shriekCounit_mono
-- name    : WeilConjectures.PoincareDuality.TraceFK.shriekCounit_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:34.99434+00:00
-- url     : https://prove2.me/theorems/c91a197d-ff26-5880-a8c5-213cd1b186fe
-- title:
--   The counit of extension by zero is a monomorphism
-- statement:
--   For an open immersion $j$, the counit $j_!j^*H\to H$ is a monomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.shriekCounit_mono {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (H : SmallEtaleAbelianSheaf X) : Mono ((shriekAdj j).counit.app H) := by sorry
