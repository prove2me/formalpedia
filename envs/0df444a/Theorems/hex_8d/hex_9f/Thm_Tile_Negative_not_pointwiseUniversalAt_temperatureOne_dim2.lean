-- Prove2me | Theorems.hex_8d.hex_9f.Thm_Tile_Negative_not_pointwiseUniversalAt_temperatureOne_dim2
-- name    : Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:24.910901+00:00
-- url     : https://prove2.me/theorems/8d9f8510-5e21-46d1-a548-dd36d2819842
-- title:
--   Theorem 1.1 (pointwise form): no 2D tile platform is universal at temperature 1 for all 2D aTAM systems
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). In this two-dimensional setting $e=\mathrm{id}$ and clean mapping is the printed condition: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock equals or is face-adjacent to a macroblock decoded to a tile of $R^*(\alpha')$ (no diagonal fuzz).
--
--   A tile platform $P=(g,U)$ of dimension $d'$ over a label type $\Lambda$ (in an arbitrary universe, with decidable equality) is a glue strength function $g$ on $\Lambda$ together with a finite set $U$ of tile types. For a class $\mathcal C$ of $d$-dimensional target systems and a slice embedding $e$, $P$ is pointwise universal at temperature 1 for $\mathcal C$ through $e$, written $\mathrm{PU}_1(P,e,\mathcal C)$, if for every $\mathcal T\in\mathcal C$ there exist a scale $m\in\mathbb Z^+$, a simulator system $\mathcal U_{\mathcal T}$ whose glue function is $g$, whose tile set is exactly $U$, whose temperature is exactly 1 and whose seed is an arbitrary finite stable assembly of tiles from $U$, and a valid $m$-block representation $R$, such that $\mathcal U_{\mathcal T}$ simulates $\mathcal T$ under $R$ through $e$. Each target carries its own glue-label type (a type in the lowest universe with decidable equality); no relabeling of targets is imposed.
--
--   Let $P$ be any two-dimensional tile platform over a label type $\Lambda$, and let $\mathrm{AllATAM}_2$ be the class of all two-dimensional aTAM systems. Then
--
--   $$\neg\,\mathrm{PU}_1\bigl(P,\ \mathrm{id},\ \mathrm{AllATAM}_2\bigr).$$
--
--   This is the paper's main result, Theorem 1.1: no tile set is intrinsically universal at temperature 1 for the class of all aTAM systems. It contrasts with the temperature-2 universal tile set of Doty, Lutz, Patitz, Schweller, Summers and Woods.
--
--   Repairs disclosed:
--
--   1. Intrinsic universality as printed (p. 12) additionally requires the seed map $\mathcal T\mapsto\sigma_{\mathcal T}$ and the representation map $\mathcal T\mapsto R$ to be computable. Any intrinsically universal tile set therefore yields $\mathrm{PU}_1$, so the negation of $\mathrm{PU}_1$ proved here is at least as strong as the printed negative statement.
--   2. The target class is the class of all two-dimensional systems, a subclass of "all aTAM systems"; a negation for the subclass implies the negation for every larger class.
--   3. The simulator tile set is two-dimensional, as in the paper's main setting ("temperature-1 aTAM in 2D", p. 3).
--
--   **Formalization Note** The platform label type lies in an arbitrary universe $u$; target label types lie in the lowest universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 4, Theorem 1.1, lines 1-2 of p. 4; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10, intrinsic universality p. 12 lines 11-25; SODA proceedings Theorem 1.1; Lean: tile 142ce52f3, Tile/Negative/Universality2D.lean:55.

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

theorem not_pointwiseUniversalAt_temperatureOne_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) AllATAM := by sorry

end Negative

end Tile
