-- Prove2me | Theorems.hex_a1.hex_6e.Thm_SPGT_S58a_exists_k4sub
-- name    : SPGT.S58a.exists_k4sub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:14:57.545176+00:00
-- url     : https://prove2.me/theorems/a16ecaa8-faa3-5f62-acb9-6e3acaac084f
-- title:
--   Every 3-connected graph contains a subdivision of $K_4$
-- statement:
--   Let $J$ be a 3-connected graph: $J$ has at least four vertices and remains connected after deleting any set of at most two vertices. Then $J$ contains a subdivision of $K_4$. That is, there are four distinct vertices $\varphi(0),\dots,\varphi(3)$ and, for each pair $i\ne j$, a path $T_{ij}$ of $J$ from $\varphi(i)$ to $\varphi(j)$, such that the interior of each path avoids the four branch vertices and all the other paths.
--
--   This is the classical fact invoked at the start of the proof of CRST 5.3 ("There is a subgraph of $H$ which is a subdivision of $K_4$").
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, Section 5, statement 5.3 and its proof (pp. 74-75); definition of degenerate appearance (p. 72).

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_92.hex_70.Def_SPGT_S58a

namespace SPGT.S58a

theorem exists_k4sub {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) : ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T := by
  sorry

end SPGT.S58a
