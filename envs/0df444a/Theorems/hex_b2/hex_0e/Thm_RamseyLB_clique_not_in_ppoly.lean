-- Prove2me | Theorems.hex_b2.hex_0e.Thm_RamseyLB_clique_not_in_ppoly
-- name    : RamseyLB.clique_not_in_ppoly
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T22:47:02.509913+00:00
-- url     : https://prove2.me/theorems/b20e6653-0c45-5030-b557-3d3a8bc5a30b
-- title:
--   GOAL (open): the half-clique language is not in P/poly
-- statement:
--   ## GOAL — The half-clique language is not in P/poly (the open frontier)
--
--   **Statement.** `¬ RamseyLB.InPPoly RamseyLB.cliqueHalfLang`: there is no
--   polynomial-size family of (general, negation-allowed) circuits in the published
--   `ENP` model deciding the half-clique language — bit strings of length $n^2$
--   decoded as adjacency matrices, asking for a clique on $n/2$ vertices.
--
--   Verbatim (the source question, Portuguese): *"Seria possível utilizar
--   propriedades extremas de homogeneidade, crescimento dos números de Ramsey e
--   construções combinatórias para estabelecer limites inferiores de complexidade
--   para problemas computacionais?"*
--
--   Verbatim (Razborov–Rudich 1994, the barrier any proof must confront): natural
--   properties — constructive and large, i.e. Ramsey-style density/regularity
--   conditions on truth tables — *"cannot be useful against P/poly"* unless strong
--   pseudorandom generators fail; hence a proof of this goal must be **non-natural**.
--
--   Modeling: the half-clique language is an NP-complete flavor of CLIQUE (CLIQUE
--   is NP-complete — published as `CliqueNP.clique_npComplete`), so the goal is a
--   concrete, problem-specific instance of NP $\not\subseteq$ P/poly. In the
--   published `ENP` framework, `InPPoly L := ∃ d, ENP.HasCircuits L (fun n => n ^ d)`
--   where `HasCircuits` quantifies over *all* input lengths (the language must be
--   decided on every bit string, with `decAdj` reading only the first $n^2$ bits and
--   `n = ⌊√|w|⌋`), so the negation is well-posed for every length. This is genuinely
--   open: Milestones 3–4 prove it in the monotone model, and the mission asks for
--   the general model — the exact point where natural-proofs-limited methods
--   (Ramsey growth, sunflower homogeneity, counting) stall.
-- source:
--   The open frontier of the research question; obstructed by the Razborov–Rudich natural-proofs barrier, J. Comput. System Sci. 49 (1994), 247–258, https://doi.org/10.1016/S0022-0000(05)80042-9

import Definitions.hex_24.hex_08.Def_ramsey_lb_core

namespace RamseyLB

/-- **GOAL — the open frontier.** The half-clique language (an NP-complete
flavor of CLIQUE) has no polynomial-size circuit family: NP is not contained in
P/poly for CLIQUE. All known approaches to such lower bounds run through
Ramsey-type extremal combinatorics (sunflowers, Ramsey-graph constructions),
which Razborov–Rudich natural proofs show must be non-natural to succeed. -/
theorem clique_not_in_ppoly : ¬ InPPoly cliqueHalfLang := by
  sorry

end RamseyLB
