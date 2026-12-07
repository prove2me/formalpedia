-- Prove2me | Theorems.hex_b6.hex_0e.Thm_StabExtentRank_lemma_2_13
-- name    : StabExtentRank.lemma_2_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:01.374227+00:00
-- url     : https://prove2.me/theorems/b60e349b-afc7-5c85-aa17-7fa0c981b44f
-- title:
--   Lemma 2.13 — overlap bound from the coefficient norm
-- statement:
--   For all vectors $|\phi\rangle,|v\rangle\in\mathcal H_n$,
--   $$|\langle\phi,v\rangle|\le\sqrt{F_S(|\phi\rangle)}\,\Lambda_S(|v\rangle).\tag{2.7}$$
--   In particular, a normalized $|v\rangle$ satisfies $\xi(|v\rangle)F_S(|v\rangle)\ge1$.
--
--   This converts an extent bound into a fidelity lower bound, which is how the rank–extent theorem yields the fidelity results of Section 6.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.13, p. 9

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.13 (Overlap bound from the coefficient norm; arXiv:2610.06819v1, p. 9). For all
vectors `ϕ, v`, `|⟨ϕ, v⟩| ≤ √(F_S(ϕ)) Λ_S(v)` (eq. (2.7)); in particular a normalized `v` satisfies
`ξ(v) F_S(v) ≥ 1`. -/
theorem lemma_2_13 (n : ℕ) :
    (∀ ϕ v : QState n, ‖inner ϕ v‖ ≤ Real.sqrt (stabFid ϕ) * lamS v) ∧
    (∀ v : QState n, normSq v = 1 → 1 ≤ extent v * stabFid v) := by sorry

end StabExtentRank
