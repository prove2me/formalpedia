-- Prove2me | Theorems.hex_60.hex_05.Thm_WeilConjectures_PoincareDuality_TraceFK_chartKummerBoundary_transfer
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartKummerBoundary_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:35:46.539787+00:00
-- url     : https://prove2.me/theorems/6005f683-9e6e-5571-ac9c-725ff5dded20
-- title:
--   The Kummer boundary is compatible with transfer
-- statement:
--   For finite flat $f$ of finite presentation with $n$ invertible, the transfer on $H^2(\mu_n)$ of the Kummer boundary of a class in $H^1(X,\mathbb G_m)$ is the Kummer boundary of its norm.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.3 and the diagram before it, p. 136 (PDF p. 152): the norm on the Kummer sequence, and cl(N(L)) = S(cl(L)) for a finite flat morphism. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Theorems.hex_af.hex_23.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_isIso
import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartKummerBoundary_transfer {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (hx : IsUnit (n : Γ(X, ⊤))) (hy : IsUnit (n : Γ(Y, ⊤))) (z : (Gm X).H 1) :
    let m := flat f (betaMu f n)
    let : IsIso m := chartMuFlat_isIso f c n hζ
    Sheaf.H.map ((finiteFlatTrace f).hom.app (mu Y n)) 2
      (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) 2
        ((HFiniteEquiv f (mu X n) 2).symm (z.comp (Kummer.shortExact n hx).extClass rfl))) =
      (Sheaf.H.map (chartNormGm f) 1 ((HFiniteEquiv f (Gm X) 1).symm z)).comp
        (Kummer.shortExact n hy).extClass rfl := by sorry
