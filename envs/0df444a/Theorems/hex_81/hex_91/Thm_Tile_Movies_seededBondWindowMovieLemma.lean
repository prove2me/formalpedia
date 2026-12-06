-- Prove2me | Theorems.hex_81.hex_91.Thm_Tile_Movies_seededBondWindowMovieLemma
-- name    : Tile.Movies.seededBondWindowMovieLemma
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:54.573681+00:00
-- url     : https://prove2.me/theorems/8191fd7d-e595-420d-b691-4c06a4aae0c9
-- title:
--   Corollary 3.4 (repaired): the Window Movie Lemma with bond-forming submovies, finite or infinite histories
-- statement:
--   Fix a $d$-dimensional aTAM system $\mathcal S$ over a label type $\Lambda$ (arbitrary universe, decidable equality) with seed $\sigma$. A history $\vec\alpha$ of $\mathcal S$ is either a finite placement run from the seed (a list of tile placements, each attachable at its moment, ending in a state $\alpha$) or a strict infinite run from the seed (one tile placed at every step $n\in\mathbb N$); its result $\alpha$ is the final assembly or the union of all stages, respectively. A window $w$ is a total two-colouring $w:\mathbb Z^d\to\{\mathrm{false},\mathrm{true}\}$ of the cells, its boundary is the set of unit faces whose two cells get different colours, and its translate by $\vec c\in\mathbb Z^d$ is $(w+\vec c)(p)=w(p-\vec c)$. The false shore of $w$ is the side intended to contain the seed. The window movie $M_{\vec\alpha,w}$ lists, in placement order, one batch for every placement that exposes a nonblank glue on a boundary face of $w$; a batch records the position and the events (position, direction, glue label) of all such faces of that tile.
--
--   An event of a history with result $\alpha$ is eventually bonded when, in $\alpha$, the tile at its position exposes the recorded glue in the recorded direction and the face carries a positive-strength bond. The seeded bond-forming submovie of a history in $w$ consists of (a) the time-zero seed events on the boundary of $w$ that are eventually bonded and (b) for each finite stage (the first $n$ placements), the window movie of that stage with each batch restricted to its eventually bonded events and empty batches dropped, all filtered against the complete result. The seeded bond-forming submovies of $\vec\alpha$ in $w$ and $\vec\beta$ in $w+\vec c$ agree up to $\vec c$ when
--
--   1. an event $x$ is an eventually bonded seed event of $\vec\beta$ in $w+\vec c$ if and only if $x-\vec c$ is an eventually bonded seed event of $\vec\alpha$ in $w$; and
--   2. for every finite list $L$ of batches, $L$ is a prefix of some stage submovie of $\vec\alpha$ in $w$ if and only if $L+\vec c$ is a prefix of some stage submovie of $\vec\beta$ in $w+\vec c$.
--
--   For two raw assemblies $\alpha,\beta$, a window $w$ and $\vec c$, write
--
--   $$\gamma_1(p)=\begin{cases}\alpha(p)&w(p)=\mathrm{false}\\ \beta(p+\vec c)&w(p)=\mathrm{true}\end{cases}\qquad \gamma_2(p)=\begin{cases}\beta(p)&(w+\vec c)(p)=\mathrm{false}\\ \alpha(p-\vec c)&(w+\vec c)(p)=\mathrm{true}\end{cases}$$
--
--   so $\gamma_1=\alpha_L\cup(\beta_R-\vec c)$ in the coordinate frame of $\alpha$ and $\gamma_2=\beta_L\cup(\alpha_R+\vec c)$ in the coordinate frame of $\beta$, where $\alpha_L,\alpha_R$ are the parts of $\alpha$ on the false and true shores of $w$, and $\beta_L,\beta_R$ the parts of $\beta$ on the false and true shores of $w+\vec c$. An assembly is producible when it is the result of a finite or infinite production from the seed of $\mathcal S$.
--
--   Let $w$ be a window, $\vec c\in\mathbb Z^d$, and $\vec\alpha,\vec\beta$ two finite-or-infinite histories of $\mathcal S$ with results $\alpha,\beta$. Assume
--
--   1. the whole seed lies on the false shore of $w$;
--   2. the whole seed lies on the false shore of $w+\vec c$;
--   3. the seeded bond-forming submovies of $\vec\alpha$ in $w$ and of $\vec\beta$ in $w+\vec c$ agree up to $\vec c$.
--
--   Then
--
--   $$\gamma_1=\alpha_L\cup(\beta_R-\vec c)\ \text{ is producible}\quad\text{and}\quad\gamma_2=\beta_L\cup(\alpha_R+\vec c)\ \text{ is producible}.$$
--
--   This is the strengthening of the Window Movie Lemma in which only glues that eventually bond across the window have to match; it is the form used when movies are compared through a finite count of bond signatures.
--
--   Repairs disclosed: the second hybrid is kept in the frame of $\beta$ (the printed form inherits the false translated-seed conclusion of Lemma 3.3, see `Tile.Negative.PrintedErrata.printed_corollary_3_4_false`); the whole seed lies on the false shores; the bond-forming submovies include the eventually bonded time-zero seed glues; movies are compared after normalization by $\vec c$, through finite prefixes. No seed-boundary clearance hypothesis is assumed.
--
--   **Formalization Note** For a finite history the stages are the prefixes of its placement list, so condition 2 reduces to equality of the translated bond-forming submovies. The label type may lie in any universe.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 17, Corollary 3.4, lines 33-38 of p. 17, with Lemma 3.3, p. 15 lines 12-26; definitions used: Definition 3.1 and window translation p. 14 lines 9-18, Definition 3.2 (window movie) p. 14 lines 30-37; bond-forming submovie p. 17 lines 26-31; SODA proceedings number of the corollary not recorded in our sources (proceedings Lemma 3.1 is the Window Movie Lemma, p. 759); repaired as in errata P6 and P7; Lean: tile 142ce52f3, Tile/Movies/SeededBondGeneral.lean:539.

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
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Definitions.hex_8a.hex_9f.Def_Tile_Movies_SeededBondGeneral
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem seededBondWindowMovieLemma (S : System d Label)
    (window : Geometry.Window d) (translation : Geometry.Position d)
    (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededBondMoviesAgreeUpToTranslation S left right window
      translation) :
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = hybridRaw (window.translate translation) (-translation)
            (right.resultRaw S) (left.resultRaw S) := by sorry

end

end Movies

end Tile
