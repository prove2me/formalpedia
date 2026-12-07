-- Prove2me | Theorems.hex_d7.hex_4f.Thm_CityGMW_gmw_catch
-- name    : CityGMW.gmw_catch
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.371096+00:00
-- url     : https://prove2.me/theorems/d74f3ef0-3ac7-5011-905b-ad463be2026e
-- title:
--   GMW 3-colouring: one round catches a cheating prover
-- statement:
--   Suppose $E$ is not 3-colourable and the commitment scheme is perfectly binding. Then for any vertex commitments $cm$ and any opening strategy $rev$ (an opening for each edge), at least one edge of $E$ is rejected: $\#\{e\in E : \text{the verifier accepts } rev(e)\} + 1 \le |E|$.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

open Classical in
/-- **One round catches a cheater.** If `E` is not 3-colourable and the commitment is
perfectly binding, then for any commitments `cm` and any opening strategy `rev`, at least
one edge of `E` is rejected. -/
theorem gmw_catch {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (hE : ¬ Colorable E) (hb : Cm.Binding)
    (cm : V → Cm.C) (rev : Edge E → Opening Cm) :
    (Finset.univ.filter fun e : Edge E => Accepts Cm cm e (rev e)).card + 1 ≤ E.card := by
  sorry

end CityGMW
