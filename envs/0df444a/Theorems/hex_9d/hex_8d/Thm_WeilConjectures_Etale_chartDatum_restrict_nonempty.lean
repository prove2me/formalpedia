-- Prove2me | Theorems.hex_9d.hex_8d.Thm_WeilConjectures_Etale_chartDatum_restrict_nonempty
-- name    : WeilConjectures.Etale.chartDatum_restrict_nonempty
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:51.108016+00:00
-- url     : https://prove2.me/theorems/9d8dd2f2-50ea-5ff8-a505-b30a2981904c
-- title:
--   Chart data restrict along open immersions
-- statement:
--   If $\iota:W\to U$ carries a chart datum and $b:W'\to W$ is an open immersion, then $b\iota$ carries a chart datum (with chart $bu$ and model $(a.P,b\,a.j,a.p)$).
--   A *chart datum* on an open immersion $\iota:W\to U$ (`ChartDatum K d j p ι`) is a flat, finitely presented, locally quasi-finite chart $u:W\to\mathbb A^d_K$ over $K$ with a finite locally projective model; `chartBaseTrace` is the chart trace $H^{2d}(P,j_!\iota_!\Lambda_\nu)\to\Lambda_\nu$ read in the canonical model $(P,\iota j,p)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.chartDatum_restrict_nonempty (K : Type) [Field K] (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P)
    (p : P ⟶ Spec (.of K)) {W W' : Scheme.{0}} (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion b]
    (hι : Nonempty (ChartDatum K d j p ι)) : Nonempty (ChartDatum K d j p (b ≫ ι)) := by sorry
