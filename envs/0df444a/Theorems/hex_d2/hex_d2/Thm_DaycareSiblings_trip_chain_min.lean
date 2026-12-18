-- Prove2me | Theorems.hex_d2.hex_d2.Thm_DaycareSiblings_trip_chain_min
-- name    : DaycareSiblings.trip_chain_min
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:16.315191+00:00
-- url     : https://prove2.me/theorems/d2d2b441-6c43-56cc-8087-712ba8a30c03
-- title:
--   Section 5.1 — the trip-chain distance is minimized at joint assignment (for metric distances)
-- statement:
--   For every family $f$ and facilities $d,d'$, $d_{f,d,d}\le d_{f,d,d'}$: given $d$, the trip-chain distance is minimized by sending the second child to the same facility. This holds when distances are metric: home distances $d_{f,d}\ge0$, facility distances $d_{d,d'}\ge0$ with $d_{d,d}=0$, and the triangle inequality $d_{f,d}\le d_{f,d'}+d_{d',d}$.
--
--   Differences from the source:
--   - reading: d_{f,d,d} ≤ d_{f,d,d′} for distances in kilometres → hypotheses d_{f,d} ≥ 0, d_{d,d′} ≥ 0, d_{d,d} = 0 and d_{f,d} ≤ d_{f,d′} + d_{d′,d}; reason: the paper's d_{f,d} and d_{d,d′} are distances in kilometres between geographic locations (pp. 14-15; geocoded, footnote 12, p. 10), which have exactly these properties; the Lean inputs are arbitrary real functions, so the properties are stated (for non-metric inputs the claim fails, e.g. d_{d,d} = 5, d_{f,d} = 1 gives d_{f,d,d} = 6 > 1 = d_{f,d,0}; sanity module); no instance of the paper is excluded
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Trip-chain distance minimized at joint assignment (Section 5.1), p. 15

import Mathlib
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel

/-!
# Trip-chain distance minimized at joint assignment (Section 5.1)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Trip-chain distance minimized at joint assignment
(Section 5.1), p. 15 (PDF 16): "For given `f` and `d`, this distance is minimized when `d′ = d`,
that is, when both children attend the same daycare and no additional commuting is required."
-/

namespace DaycareSiblings

/-- **Trip-chain distance minimized at joint assignment** (Section 5.1, p. 15).

For every `d`, `d′`: `d_{f,d,d} ≤ d_{f,d,d′}`.

Correction: the claim needs metric distances, which the paper does not state (its distances are
geocoded kilometres): home distances `d_{f,d} ≥ 0`, facility distances `d_{d,d′} ≥ 0` with
`d_{d,d} = 0`, and the triangle inequality `d_{f,d} ≤ d_{f,d′} + d_{d′,d}`. -/
theorem trip_chain_min {D : Type*} [DecidableEq D] (homeDist : D → ℝ) (facDist : D → D → ℝ)
    (parental : D)
    (hhome : ∀ d, 0 ≤ homeDist d) (hfac : ∀ d d', 0 ≤ facDist d d')
    (hself : ∀ d, facDist d d = 0)
    (htri : ∀ d d', homeDist d ≤ homeDist d' + facDist d' d)
    (d d' : D) :
    tripChain homeDist facDist parental d d ≤ tripChain homeDist facDist parental d d' := by sorry

end DaycareSiblings
