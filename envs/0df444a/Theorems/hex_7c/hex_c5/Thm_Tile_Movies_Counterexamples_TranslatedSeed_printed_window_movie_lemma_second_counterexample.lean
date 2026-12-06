-- Prove2me | Theorems.hex_7c.hex_c5.Thm_Tile_Movies_Counterexamples_TranslatedSeed_printed_window_movie_lemma_second_counterexample
-- name    : Tile.Movies.Counterexamples.TranslatedSeed.printed_window_movie_lemma_second_counterexample
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:22.845796+00:00
-- url     : https://prove2.me/theorems/7cc59810-f192-4488-8267-fa4293c45e99
-- title:
--   Erratum: conclusion (2) of the Window Movie Lemma (Lemma 3.3) fails for a one-tile terminal system
-- statement:
--   Consider the two-dimensional system $\mathcal S_0$ over the one-element label type with a single tile type $b$ whose four faces are blank, tile set $\{b\}$, temperature $1$, and seed $\sigma_0$ consisting of $b$ at the origin $(0,0)$. Since $b$ exposes no glue, nothing can attach and the seed is the only producible assembly. Let $w$ be the window with $w(p)=\mathrm{true}$ exactly when $p_x\ge1$, let $\vec c=(2,0)$, so that $(w+\vec c)(p)=\mathrm{true}$ exactly when $p_x\ge3$, and let $\gamma$ be the seed translated by $-\vec c$: the configuration with $b$ at $(-2,0)$ and nothing else.
--
--   Write $M(L,v)$ for the window movie of a placement list $L$ in a window $v$ (one batch per placement exposing a nonblank glue on a boundary face). The theorem asserts the conjunction:
--
--   1. the empty placement list is a valid run of $\mathcal S_0$ from the seed to the seed;
--   2. $M([\,],w)$ equals $M([\,],w+\vec c)$ translated by $-\vec c$;
--   3. the seed lies on the false shore of $w$;
--   4. the seed lies on the false shore of $w+\vec c$;
--   5. no assembly produced (finitely or infinitely) from the seed of $\mathcal S_0$ equals $\gamma$:
--
--   $$\neg\,\exists\,\beta\ \bigl(\sigma_0\to_{\mathcal S_0}\beta\ \wedge\ \beta=\sigma_0-\vec c\bigr).$$
--
--   Taking both histories of Lemma 3.3 to be the seed history (so $\alpha=\beta=\sigma_0$, $\alpha_R=\emptyset$, $\beta_L=\sigma_0$), items 1 to 4 are its hypotheses, and $\gamma=(\beta_L-\vec c)\cup\alpha_R$ is the assembly that its printed conclusion (2) declares producible. Item 5 shows that conclusion fails: translating the seed-side component moves the anchored seed tile. The repaired lemma `Tile.Movies.seededWindowMovieLemma` keeps the second hybrid in the frame of $\beta$, where it is the seed itself.
--
--   **Formalization Note** Item 2 compares placement movies only; because every face of $b$ is blank, the time-zero seed glues on any window are empty too, so the instance also meets the hypotheses of the repaired, time-zero-inclusive movie agreement.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 15, Lemma 3.3, conclusion (2), lines 12-26 of p. 15, refuted as printed; definitions used: Definition 3.1 and window translation p. 14 lines 9-18, Definition 3.2 (window movie) p. 14 lines 30-37; SODA proceedings Lemma 3.1 (2) (p. 759); erratum P6; Lean: tile 142ce52f3, Tile/Movies/Counterexamples/TranslatedSeed.lean:261.

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Definitions.hex_13.hex_63.Def_Tile_Movies_Counterexamples_TranslatedSeed
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeed

open ATAM

theorem printed_window_movie_lemma_second_counterexample :
    system.PlacementRun system.seedState [] system.seedState ∧
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) ∧
    system.seed.support ⊆ window.shore false ∧
    system.seed.support ⊆ (window.translate shift).shore false ∧
    ¬∃ finish : system.State,
      system.Produces system.seedState finish ∧
        finish.1 = printedSecondHybrid := by sorry

end TranslatedSeed

end Counterexamples

end Movies

end Tile
