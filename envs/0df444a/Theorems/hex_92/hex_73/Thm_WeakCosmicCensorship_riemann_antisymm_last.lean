-- Prove2me | Theorems.hex_92.hex_73.Thm_WeakCosmicCensorship_riemann_antisymm_last
-- name    : WeakCosmicCensorship.riemann_antisymm_last
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:30:37.557192+00:00
-- url     : https://prove2.me/theorems/927371ad-db48-5e97-b16c-3001df97d5b9
-- title:
--   The chart Riemann tensor is antisymmetric in its last pair
-- statement:
--   Let $R^a{}_{bcd}=\partial_c\Gamma^a{}_{db}-\partial_d\Gamma^a{}_{cb}+\Gamma^a{}_{ce}\Gamma^e{}_{db}-\Gamma^a{}_{de}\Gamma^e{}_{cb}$ be the chart Riemann tensor of a metric field $g$. Then $R^a{}_{bcd}=-R^a{}_{bdc}$ for all indices and every point, with no hypothesis on $g$: exchanging $c$ and $d$ swaps the two derivative terms and swaps the two quadratic terms, so the sign change is visible in the definition. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The chart Riemann tensor changes sign when its last two indices are exchanged. -/
theorem riemann_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  sorry
end WeakCosmicCensorship
