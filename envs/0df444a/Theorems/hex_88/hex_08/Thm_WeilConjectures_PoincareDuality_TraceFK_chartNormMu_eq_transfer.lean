-- Prove2me | Theorems.hex_88.hex_08.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_eq_transfer
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormMu_eq_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:35:26.531917+00:00
-- url     : https://prove2.me/theorems/8808f584-2563-5631-850e-a30aad8dc672
-- title:
--   The norm on μ_n is the transfer
-- statement:
--   For finite flat $f$ of finite presentation over a curve with a primitive $n$-th root of unity, the norm $f_*\mu_n\to\mu_n$ is the transfer of the finite flat trace.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.3 and the diagram before it, p. 136 (PDF p. 152): the norm on the Kummer sequence, and cl(N(L)) = S(cl(L)) for a finite flat morphism. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Mathlib
import Definitions.hex_6e.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKChartNormKummer

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormMu_eq_transfer {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (smallEtalePushforward f).map (flat f (betaMu f n)) ≫ chartNormMu f n =
      (finiteFlatTrace f).hom.app (mu Y n) := by sorry
