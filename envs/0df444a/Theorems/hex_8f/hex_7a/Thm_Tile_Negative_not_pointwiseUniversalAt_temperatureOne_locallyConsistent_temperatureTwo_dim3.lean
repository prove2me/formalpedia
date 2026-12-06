-- Prove2me | Theorems.hex_8f.hex_7a.Thm_Tile_Negative_not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3
-- name    : Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:19.480917+00:00
-- url     : https://prove2.me/theorems/8f7a09f8-4474-4900-91c3-e4339024e17d
-- title:
--   Strengthened Theorem 1.5 (3D simulator, repaired clean mapping): no 3D platform is universal at temperature 1 for 2D locally consistent temperature-2 systems
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). Here the target plane is the macroblock plane $z=0$ of the three-dimensional simulator, $e(x,y)=(x,y,0)$ with projection $(x,y,z)\mapsto(x,y)$. Clean mapping follows the repaired convention P4 of the formalization's errata: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock $p\in\mathbb Z^3$ equals or is face-adjacent, in the simulator macrogrid, to $e(q)$ for some cell $q$ occupied in $R^*(\alpha')$. The printed formula (p. 11) is ill-typed when $d=d'-1$, and read literally by zeroing the third coordinate it bounds no macro-height; the repair allows fuzz in the two blocks directly above and below a represented block and nowhere at height $|z|\ge2$ (apart from the origin case). The three-dimensional statement is asserted for this reading only.
--
--   A tile platform $P=(g,U)$ of dimension $d'$ over a label type $\Lambda$ (in an arbitrary universe, with decidable equality) is a glue strength function $g$ on $\Lambda$ together with a finite set $U$ of tile types. For a class $\mathcal C$ of $d$-dimensional target systems and a slice embedding $e$, $P$ is pointwise universal at temperature 1 for $\mathcal C$ through $e$, written $\mathrm{PU}_1(P,e,\mathcal C)$, if for every $\mathcal T\in\mathcal C$ there exist a scale $m\in\mathbb Z^+$, a simulator system $\mathcal U_{\mathcal T}$ whose glue function is $g$, whose tile set is exactly $U$, whose temperature is exactly 1 and whose seed is an arbitrary finite stable assembly of tiles from $U$, and a valid $m$-block representation $R$, such that $\mathcal U_{\mathcal T}$ simulates $\mathcal T$ under $R$ through $e$. Each target carries its own glue-label type (a type in the lowest universe with decidable equality); no relabeling of targets is imposed.
--
--   Let $\mathrm{LC}_2^{\tau=2}$ be the class of two-dimensional aTAM systems that are locally consistent and have temperature exactly $2$, and $e_{2\to3}(x,y)=(x,y,0)$. For every three-dimensional tile platform $P$ over a label type $\Lambda$,
--
--   $$\neg\,\mathrm{PU}_1\bigl(P,\ e_{2\to3},\ \mathrm{LC}_2^{\tau=2}\bigr).$$
--
--   This strengthens the three-dimensional Theorem 1.5 node, since the target class is smaller; it is not a separately printed statement.
--
--   Repairs disclosed: pointwise universality without computability, two-dimensional targets in the plane $z=0$, and clean mapping by convention P4.
--
--   The paper takes local consistency from reference [18] without restating it. Here a glue port is either blank or a label, and a mismatch is any pair of face-adjacent tiles whose ports on the common face differ, so a blank face against a labelled face also counts as a mismatch; this is the stricter of the readings in use (some later papers forbid only two different non-blank glues). A stricter reading makes the class of locally consistent systems smaller, so an impossibility statement for that class is at least as strong as under the weaker reading, and $\mathcal T_{18}$ satisfies the stricter one.
--
--   **Formalization Note** The platform label type lies in an arbitrary universe $u$; target label types lie in the lowest universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.5, lines 9-11 of p. 5, with the preceding remark, lines 2-7 of p. 5 (strengthening: target temperature fixed to 2, not a printed statement); definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10, intrinsic universality p. 12 lines 11-25; SODA proceedings Theorem 1.4; clean mapping read by erratum P4 (proceedings p. 757, long edition p. 11); Lean: tile 142ce52f3, Tile/Negative/Universality3D.lean:66.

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

theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) := by sorry

end Negative

end Tile
