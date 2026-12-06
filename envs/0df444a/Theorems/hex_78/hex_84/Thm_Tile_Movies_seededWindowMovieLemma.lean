-- Prove2me | Theorems.hex_78.hex_84.Thm_Tile_Movies_seededWindowMovieLemma
-- name    : Tile.Movies.seededWindowMovieLemma
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:37.982237+00:00
-- url     : https://prove2.me/theorems/78842a7a-93d0-4952-ac78-17055a23d8f7
-- title:
--   Window Movie Lemma (Lemma 3.3, repaired): both natural-frame hybrids are producible, finite or infinite histories
-- statement:
--   Fix a $d$-dimensional aTAM system $\mathcal S$ over a label type $\Lambda$ (arbitrary universe, decidable equality) with seed $\sigma$. A history $\vec\alpha$ of $\mathcal S$ is either a finite placement run from the seed (a list of tile placements, each attachable at its moment, ending in a state $\alpha$) or a strict infinite run from the seed (one tile placed at every step $n\in\mathbb N$); its result $\alpha$ is the final assembly or the union of all stages, respectively. A window $w$ is a total two-colouring $w:\mathbb Z^d\to\{\mathrm{false},\mathrm{true}\}$ of the cells, its boundary is the set of unit faces whose two cells get different colours, and its translate by $\vec c\in\mathbb Z^d$ is $(w+\vec c)(p)=w(p-\vec c)$. The false shore of $w$ is the side intended to contain the seed. The window movie $M_{\vec\alpha,w}$ lists, in placement order, one batch for every placement that exposes a nonblank glue on a boundary face of $w$; a batch records the position and the events (position, direction, glue label) of all such faces of that tile.
--
--   The seeded movie of a history in $w$ adds to the window movie a time-zero component: the finite set of events (position, direction, label) of the nonblank seed glues on boundary faces of $w$. Two histories $\vec\alpha$ (window $w$) and $\vec\beta$ (window $w+\vec c$) have agreeing seeded movies up to $\vec c$, by cases on their kinds:
--
--   1. both finite: the seeded movie of $\vec\alpha$ in $w$ equals the seeded movie of $\vec\beta$ in $w+\vec c$ translated by $-\vec c$ (both components);
--   2. $\vec\alpha$ finite, $\vec\beta$ infinite: the movie of the first $n$ placements of $\vec\beta$ in $w+\vec c$ equals the movie of $\vec\alpha$ in $w$ translated by $\vec c$ for all large $n$, and the two seed-event sets agree after translation by $-\vec c$;
--   3. $\vec\alpha$ infinite, $\vec\beta$ finite: the same condition with the roles of the two histories exchanged and $\vec c$ replaced by $-\vec c$;
--   4. both infinite: for every finite list $L$ of batches, $L$ is a prefix of the movie of some finite stage of $\vec\alpha$ in $w$ if and only if $L+\vec c$ is a prefix of the movie of some finite stage of $\vec\beta$ in $w+\vec c$, and the two seed-event sets agree after translation by $-\vec c$.
--
--   For two raw assemblies $\alpha,\beta$, a window $w$ and $\vec c$, write
--
--   $$\gamma_1(p)=\begin{cases}\alpha(p)&w(p)=\mathrm{false}\\ \beta(p+\vec c)&w(p)=\mathrm{true}\end{cases}\qquad \gamma_2(p)=\begin{cases}\beta(p)&(w+\vec c)(p)=\mathrm{false}\\ \alpha(p-\vec c)&(w+\vec c)(p)=\mathrm{true}\end{cases}$$
--
--   so $\gamma_1=\alpha_L\cup(\beta_R-\vec c)$ in the coordinate frame of $\alpha$ and $\gamma_2=\beta_L\cup(\alpha_R+\vec c)$ in the coordinate frame of $\beta$, where $\alpha_L,\alpha_R$ are the parts of $\alpha$ on the false and true shores of $w$, and $\beta_L,\beta_R$ the parts of $\beta$ on the false and true shores of $w+\vec c$. An assembly is producible when it is the result of a finite or infinite production from the seed of $\mathcal S$.
--
--   Let $w$ be a window, $\vec c\in\mathbb Z^d$, and $\vec\alpha,\vec\beta$ two histories of $\mathcal S$ with results $\alpha,\beta$. Assume
--
--   1. the whole seed $\sigma$ lies on the false shore of $w$;
--   2. the whole seed $\sigma$ lies on the false shore of $w+\vec c$;
--   3. the seeded movies of $\vec\alpha$ in $w$ and of $\vec\beta$ in $w+\vec c$ agree up to $\vec c$.
--
--   Then
--
--   $$\gamma_1=\alpha_L\cup(\beta_R-\vec c)\ \text{ is producible}\quad\text{and}\quad\gamma_2=\beta_L\cup(\alpha_R+\vec c)\ \text{ is producible}.$$
--
--   This is the paper's splicing tool: from two histories whose window movies agree it builds two new producible assemblies, which is how the non-simulation proofs construct invalid simulator assemblies; it applies at any temperature and to infinite assemblies.
--
--   Repairs disclosed:
--
--   1. The printed second conclusion is $(\beta_L-\vec c)\cup\alpha_R$, in the frame of $\alpha$. It is false (it moves the anchored seed; see the node `Tile.Movies.Counterexamples.TranslatedSeed.printed_window_movie_lemma_second_counterexample`). Here the second hybrid is kept in the frame of $\beta$, which keeps both directions of the lemma.
--   2. The printed hypothesis that $\alpha_L,\beta_L$ contain the seed tiles is made precise as: the whole (finite) seed lies on the false shore of both windows.
--   3. The movies include the time-zero seed glues on the window, which the printed Definition 3.2 does not mention; this supplies the seed side of the boundary interface.
--   4. The printed equality $M_{\vec\alpha,w}=M_{\vec\beta,w'}$ compares absolute positions in two translated windows; the agreement here normalizes by $\vec c$. For infinite histories, equality of infinite movies is expressed by prefixes (both infinite) or eventual equality (one infinite).
--
--   **Formalization Note** Windows are total Boolean side predicates, equivalent to the cut-sets of Definition 3.1. The label type may lie in any universe. Producibility allows finite and infinite productions.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 15, Lemma 3.3 (Window movie lemma), lines 12-26 of p. 15; definitions used: Definition 3.1 and window translation p. 14 lines 9-18, Definition 3.2 (window movie) p. 14 lines 30-37; SODA proceedings Lemma 3.1 (p. 759); repaired as in errata P6 (second hybrid in its own frame) and P7 (time-zero seed interface, whole seed on the retained shores); Lean: tile 142ce52f3, Tile/Movies/SeededGeneral.lean:126.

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
import Definitions.hex_87.hex_cf.Def_Tile_Movies_SeededGeneral
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace SeededSource

end SeededSource

theorem seededWindowMovieLemma
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (left right : SeededSource S)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hagrees : SeededSourcesAgreeUpToTranslation S left right window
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
