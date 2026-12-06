-- Prove2me | Theorems.hex_be.hex_42.Thm_Tile_Negative_not_pointwiseUniversalAt_temperatureOne_dim3
-- name    : Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:22.256983+00:00
-- url     : https://prove2.me/theorems/be42db53-d425-4169-b961-05eecebb1e37
-- title:
--   Theorem 1.2 (pointwise form, repaired clean mapping): no 3D tile platform is universal at temperature 1 for all 2D aTAM systems
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). Here the target plane is the macroblock plane $z=0$ of the three-dimensional simulator, $e(x,y)=(x,y,0)$ with projection $(x,y,z)\mapsto(x,y)$. Clean mapping follows the repaired convention P4 of the formalization's errata: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock $p\in\mathbb Z^3$ equals or is face-adjacent, in the simulator macrogrid, to $e(q)$ for some cell $q$ occupied in $R^*(\alpha')$. The printed formula (p. 11) is ill-typed when $d=d'-1$, and read literally by zeroing the third coordinate it bounds no macro-height; the repair allows fuzz in the two blocks directly above and below a represented block and nowhere at height $|z|\ge2$ (apart from the origin case). The three-dimensional statement is asserted for this reading only.
--
--   A tile platform $P=(g,U)$ of dimension $d'$ over a label type $\Lambda$ (in an arbitrary universe, with decidable equality) is a glue strength function $g$ on $\Lambda$ together with a finite set $U$ of tile types. For a class $\mathcal C$ of $d$-dimensional target systems and a slice embedding $e$, $P$ is pointwise universal at temperature 1 for $\mathcal C$ through $e$, written $\mathrm{PU}_1(P,e,\mathcal C)$, if for every $\mathcal T\in\mathcal C$ there exist a scale $m\in\mathbb Z^+$, a simulator system $\mathcal U_{\mathcal T}$ whose glue function is $g$, whose tile set is exactly $U$, whose temperature is exactly 1 and whose seed is an arbitrary finite stable assembly of tiles from $U$, and a valid $m$-block representation $R$, such that $\mathcal U_{\mathcal T}$ simulates $\mathcal T$ under $R$ through $e$. Each target carries its own glue-label type (a type in the lowest universe with decidable equality); no relabeling of targets is imposed.
--
--   Let $P$ be any three-dimensional tile platform over a label type $\Lambda$, let $\mathrm{AllATAM}_2$ be the class of all two-dimensional aTAM systems, and let $e_{2\to3}(x,y)=(x,y,0)$. Then
--
--   $$\neg\,\mathrm{PU}_1\bigl(P,\ e_{2\to3},\ \mathrm{AllATAM}_2\bigr).$$
--
--   This is Theorem 1.2: even in three dimensions, temperature 1 admits no intrinsically universal tile set, although three-dimensional temperature-1 systems can simulate Turing machines.
--
--   Repairs disclosed:
--
--   1. Intrinsic universality as printed (p. 12) additionally requires the seed map $\mathcal T\mapsto\sigma_{\mathcal T}$ and the representation map $\mathcal T\mapsto R$ to be computable. Any intrinsically universal tile set therefore yields $\mathrm{PU}_1$, so the negation of $\mathrm{PU}_1$ proved here is at least as strong as the printed negative statement.
--   2. The printed class is all aTAM systems; this node uses the two-dimensional targets, simulated in the plane $z=0$ as the printed definition prescribes, which is a subclass.
--   3. Clean mapping is the repaired convention P4 described above; the theorem is not claimed for the literal, ill-typed printed formula.
--
--   Erratum to Theorem 1.3. Printed Theorem 1.3 (p. 4) claims a three-dimensional tile set that is intrinsically universal at temperature 1 for the class of all two-dimensional aTAM systems. As a proposition its negation is exactly this node, so this node is also the refutation of printed Theorem 1.3: an intrinsically universal tile set (with computable seed and representation maps) yields $\mathrm{PU}_1$, and the class contains the temperature-2 system $\mathcal T_{18}$ of Figure 4, which by Theorem 1.6 no three-dimensional temperature-1 system simulates. The intended statement restricts the targets to two-dimensional temperature-1 systems (erratum P2); this node does not refute that repaired statement. The executable form, that no computable compiler for $P$ covers all two-dimensional targets, follows at once and is proved in the same solution.
--
--   **Formalization Note** The platform label type lies in an arbitrary universe $u$; target label types lie in the lowest universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 4, Theorem 1.2, lines 13-14 of p. 4; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10, intrinsic universality p. 12 lines 11-25; SODA proceedings Theorem 1.2; clean mapping read by erratum P4 (proceedings p. 757, long edition p. 11); Lean: tile 142ce52f3, Tile/Negative/Universality3D.lean:35; also refutes printed Theorem 1.3, long edition p. 4 lines 32-33 (SODA proceedings Theorem 1.3, p. 754), erratum P2; Lean: Tile/Negative/PrintedErrata.lean:192 and :210.

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

theorem not_pointwiseUniversalAt_temperatureOne_dim3
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3 AllATAM := by sorry

end Negative

end Tile
