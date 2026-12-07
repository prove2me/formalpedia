-- Prove2me | Theorems.hex_a8.hex_00.Thm_ErdosHajnal_bull
-- name    : ErdosHajnal.bull
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:53:36.614798+00:00
-- url     : https://prove2.me/theorems/a8008ab2-eede-51a8-bbdf-a770ed570278
-- title:
--   Erdős–Hajnal for the bull, with exponent $1/4$
-- statement:
--   Let the bull be the five-vertex graph formed by a triangle with two pendant edges at two distinct vertices of the triangle. Every finite bull-free graph $G$ has a clique or an independent set on at least $|G|^{1/4}$ vertices. The exponent $1/4$ is the one proved by Chudnovsky and Safra, not an unspecified positive constant.
-- source:
--   M. Chudnovsky and S. Safra, The Erdős–Hajnal conjecture for bull-free graphs, J. Combin. Theory Ser. B 98 (2008), 1301–1310, https://doi.org/10.1016/j.jctb.2008.02.005. Abstract: every bull-free graph on $n$ vertices contains a clique or a stable set of size $n^{1/4}$.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem bull {V : Type} [Fintype V] (G : SimpleGraph V) (hfree : ¬ bullGraph ⊴ G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) := by
  sorry

end ErdosHajnal
