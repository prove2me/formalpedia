-- Prove2me | Theorems.hex_cb.hex_e6.Thm_StabExtentRank_lemma_3_1
-- name    : StabExtentRank.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:55.196632+00:00
-- url     : https://prove2.me/theorems/cbe612bb-2c4e-5930-a8b5-a36e173a3d98
-- title:
--   Lemma 3.1 — dimension bound
-- statement:
--   If $C$ is a stabilizer code of dimension $d$, then every $|v\rangle\in C$ satisfies
--   $$\Lambda_S(|v\rangle)^2\le d\,\||v\rangle\|^2.\tag{3.1}$$
--
--   This is the basic estimate inside a cluster of the clustering argument.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 3.1, p. 11

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 3.1 (Dimension bound; arXiv:2610.06819v1, p. 11). If `C` is a stabilizer code of
dimension `d`, every `v ∈ C` satisfies `Λ_S(v)² ≤ d ‖v‖²` (eq. (3.1)). -/
theorem lemma_3_1 {n : ℕ} (C : Submodule ℂ (QState n)) (hC : IsStabilizerCode C)
    (v : QState n) (hv : v ∈ C) :
    lamS v ^ 2 ≤ (Module.finrank ℂ C : ℝ) * normSq v := by sorry

end StabExtentRank
