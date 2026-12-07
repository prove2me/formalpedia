-- Prove2me | Theorems.hex_8f.hex_94.Thm_CityGMW_gmw_sound
-- name    : CityGMW.gmw_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:04.444411+00:00
-- url     : https://prove2.me/theorems/8f9490f8-a0e5-504b-9f93-16c342504135
-- title:
--   GMW 3-colouring: soundness of k sequential repetitions
-- statement:
--   Suppose $E$ is nonempty and not 3-colourable and the commitment scheme is perfectly binding. Then every prover $P$ (unbounded, whose round-$i$ commitments and openings may depend on its coins and all earlier challenges) is accepted in all $k$ rounds with probability at most $(1-1/|E|)^k$, over its coins and $k$ independent uniform challenge edges.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

/-- **Soundness of `k` sequential repetitions.** If `E` is nonempty and not 3-colourable
and the commitment is perfectly binding, then every (unbounded, adaptive) prover is
accepted in all `k` rounds with probability at most `(1 - 1/|E|)^k`, over its coins and
`k` independent uniform challenge edges. -/
theorem gmw_sound {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (hE : ¬ Colorable E) (hne : E.Nonempty) (hb : Cm.Binding)
    (P : Prover Cm V E) (k : ℕ) :
    prob (fun w : P.Ω × (Fin k → Edge E) => AcceptsAll Cm P k w.1 w.2) ≤
      (1 - 1 / (E.card : ℝ)) ^ k := by
  sorry

end CityGMW
