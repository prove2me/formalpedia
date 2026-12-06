-- Prove2me | Theorems.hex_79.hex_07.Thm_Tile_Negative_not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim2
-- name    : Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:32.957951+00:00
-- url     : https://prove2.me/theorems/7907fdda-54e7-4c48-9000-2f52223f5040
-- title:
--   Strengthened Theorem 1.5 (2D simulator): no 2D platform is universal at temperature 1 for locally consistent temperature-2 systems
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). In this two-dimensional setting $e=\mathrm{id}$ and clean mapping is the printed condition: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock equals or is face-adjacent to a macroblock decoded to a tile of $R^*(\alpha')$ (no diagonal fuzz).
--
--   A tile platform $P=(g,U)$ of dimension $d'$ over a label type $\Lambda$ (in an arbitrary universe, with decidable equality) is a glue strength function $g$ on $\Lambda$ together with a finite set $U$ of tile types. For a class $\mathcal C$ of $d$-dimensional target systems and a slice embedding $e$, $P$ is pointwise universal at temperature 1 for $\mathcal C$ through $e$, written $\mathrm{PU}_1(P,e,\mathcal C)$, if for every $\mathcal T\in\mathcal C$ there exist a scale $m\in\mathbb Z^+$, a simulator system $\mathcal U_{\mathcal T}$ whose glue function is $g$, whose tile set is exactly $U$, whose temperature is exactly 1 and whose seed is an arbitrary finite stable assembly of tiles from $U$, and a valid $m$-block representation $R$, such that $\mathcal U_{\mathcal T}$ simulates $\mathcal T$ under $R$ through $e$. Each target carries its own glue-label type (a type in the lowest universe with decidable equality); no relabeling of targets is imposed.
--
--   Let $\mathrm{LC}_2^{\tau=2}$ be the class of two-dimensional aTAM systems that are locally consistent (every attachment enabled at a producible assembly binds with strength exactly the temperature, and no producible assembly has a glue mismatch between face-adjacent tiles) and whose temperature is exactly $2$. For every two-dimensional tile platform $P$ over a label type $\Lambda$,
--
--   $$\neg\,\mathrm{PU}_1\bigl(P,\ \mathrm{id},\ \mathrm{LC}_2^{\tau=2}\bigr).$$
--
--   This strengthens Theorem 1.5: the class is smaller than the class of all locally consistent systems, so this negation implies the two-dimensional Theorem 1.5 node. It is not a separately printed statement; it records that the obstruction already lives among locally consistent temperature-2 targets.
--
--   Repairs disclosed: as for the two-dimensional Theorem 1.5 node (pointwise universality without computability, two-dimensional platforms and targets).
--
--   The paper takes local consistency from reference [18] without restating it. Here a glue port is either blank or a label, and a mismatch is any pair of face-adjacent tiles whose ports on the common face differ, so a blank face against a labelled face also counts as a mismatch; this is the stricter of the readings in use (some later papers forbid only two different non-blank glues). A stricter reading makes the class of locally consistent systems smaller, so an impossibility statement for that class is at least as strong as under the weaker reading, and $\mathcal T_{18}$ satisfies the stricter one.
--
--   **Formalization Note** The platform label type lies in an arbitrary universe $u$; target label types lie in the lowest universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.5, lines 9-11 of p. 5, with the preceding remark, lines 2-7 of p. 5 (strengthening: target temperature fixed to 2, not a printed statement); definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10, intrinsic universality p. 12 lines 11-25; SODA proceedings Theorem 1.4; Lean: tile 142ce52f3, Tile/Negative/Universality2D.lean:81.

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2)
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) := by sorry

end Negative

end Tile
