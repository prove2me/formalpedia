-- Prove2me | Theorems.hex_90.hex_ca.Thm_Tile_Negative_not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2
-- name    : Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:32.896557+00:00
-- url     : https://prove2.me/theorems/90cadf2b-6b6e-4dc7-a7f0-c9f4432a91f7
-- title:
--   Theorem 1.5 (2D simulator, pointwise form): no 2D platform is universal at temperature 1 for locally consistent systems
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). In this two-dimensional setting $e=\mathrm{id}$ and clean mapping is the printed condition: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock equals or is face-adjacent to a macroblock decoded to a tile of $R^*(\alpha')$ (no diagonal fuzz).
--
--   A tile platform $P=(g,U)$ of dimension $d'$ over a label type $\Lambda$ (in an arbitrary universe, with decidable equality) is a glue strength function $g$ on $\Lambda$ together with a finite set $U$ of tile types. For a class $\mathcal C$ of $d$-dimensional target systems and a slice embedding $e$, $P$ is pointwise universal at temperature 1 for $\mathcal C$ through $e$, written $\mathrm{PU}_1(P,e,\mathcal C)$, if for every $\mathcal T\in\mathcal C$ there exist a scale $m\in\mathbb Z^+$, a simulator system $\mathcal U_{\mathcal T}$ whose glue function is $g$, whose tile set is exactly $U$, whose temperature is exactly 1 and whose seed is an arbitrary finite stable assembly of tiles from $U$, and a valid $m$-block representation $R$, such that $\mathcal U_{\mathcal T}$ simulates $\mathcal T$ under $R$ through $e$. Each target carries its own glue-label type (a type in the lowest universe with decidable equality); no relabeling of targets is imposed.
--
--   A system is locally consistent (Doty et al.) when every attachment enabled at a producible assembly binds with total strength exactly the temperature, and no producible assembly has two face-adjacent tiles exposing different glue ports on their common face. Let $\mathrm{LC}_2$ be the class of all two-dimensional locally consistent aTAM systems (of any temperature). For every two-dimensional tile platform $P$ over a label type $\Lambda$,
--
--   $$\neg\,\mathrm{PU}_1\bigl(P,\ \mathrm{id},\ \mathrm{LC}_2\bigr).$$
--
--   This is Theorem 1.5 for two-dimensional simulators: temperature 1 cannot even simulate the locally consistent systems, for which a temperature-2 locally consistent universal tile set exists.
--
--   Repairs disclosed:
--
--   1. Intrinsic universality as printed (p. 12) additionally requires the seed map $\mathcal T\mapsto\sigma_{\mathcal T}$ and the representation map $\mathcal T\mapsto R$ to be computable. Any intrinsically universal tile set therefore yields $\mathrm{PU}_1$, so the negation of $\mathrm{PU}_1$ proved here is at least as strong as the printed negative statement.
--   2. The printed theorem does not fix the dimension of the tile set or of the targets; this node takes two-dimensional platforms and two-dimensional targets (a subclass of the targets). The three-dimensional platform form is a separate node.
--
--   The paper takes local consistency from reference [18] without restating it. Here a glue port is either blank or a label, and a mismatch is any pair of face-adjacent tiles whose ports on the common face differ, so a blank face against a labelled face also counts as a mismatch; this is the stricter of the readings in use (some later papers forbid only two different non-blank glues). A stricter reading makes the class of locally consistent systems smaller, so an impossibility statement for that class is at least as strong as under the weaker reading, and $\mathcal T_{18}$ satisfies the stricter one.
--
--   **Formalization Note** The platform label type lies in an arbitrary universe $u$; target label types lie in the lowest universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.5, lines 9-11 of p. 5, with the preceding remark, lines 2-7 of p. 5; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10, intrinsic universality p. 12 lines 11-25; SODA proceedings Theorem 1.4; Lean: tile 142ce52f3, Tile/Negative/Universality2D.lean:68.

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) LocallyConsistentATAM := by sorry

end Negative

end Tile
