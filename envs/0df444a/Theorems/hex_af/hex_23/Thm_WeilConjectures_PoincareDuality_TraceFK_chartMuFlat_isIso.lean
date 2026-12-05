-- Prove2me | Theorems.hex_af.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_isIso
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:25:46.954396+00:00
-- url     : https://prove2.me/theorems/af239bbd-1e38-5770-85e9-8fb22bfff882
-- title:
--   The adjoint of the pullback of μ_n is an isomorphism
-- statement:
--   For $f:X\to Y$ over a field $k$ containing a primitive $n$-th root of unity, the map $f^*\mu_{n,Y}\to\mu_{n,X}$ adjoint to the pullback of $\mu_n$ is an isomorphism.
-- source:
--   Auxiliary lemma of this formalization (étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_isIso {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    IsIso (flat f (betaMu f n)) := by sorry
