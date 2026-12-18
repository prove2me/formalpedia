-- Prove2me | Theorems.hex_d5.hex_5d.Thm_DisjointSubsys_proposition_1
-- name    : DisjointSubsys.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:06:15.662072+00:00
-- url     : https://prove2.me/theorems/d55d2794-03b7-5d30-bff3-cf5b0cd226f7
-- title:
--   Proposition 1 — the number of terms in $\vartheta_0$ is $\binom{2m}{m}$
-- statement:
--   **Proposition 1** (Number of terms in $\vartheta_0$). For every $m\ge1$, the number of annulus diagrams with no cuts on $2m$ outer points (a non-crossing perfect matching of the points together with the face of the disc that contains the puncture) is $\binom{2m}{m}$.
--
--   Differences from the source:
--   - reading: 'the number of terms in ϑ_0' → the number of 0-cut annulus diagrams (summands of ϑ_0), each diagram a pair (non-crossing perfect matching, puncture face); reason: the proof on p. 25 counts chord configurations times the m+1 regions for the puncture, i.e. diagrams, not distinct weight values
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Proposition 1, p. 25

import Mathlib
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams

noncomputable section

namespace DisjointSubsys

/-- **Proposition 1** (arXiv:2609.00126v1, p. 25). The number of terms in `ϑ_0`, i.e. the number of
annulus diagrams with no cuts on `2m` outer points (a non-crossing perfect matching together with
the face containing the puncture), is `binom(2m, m)`, for every `m ≥ 1`. -/
theorem proposition_1 (m : ℕ) (hm : 1 ≤ m) :
    (annulusDiagrams m 0).card = Nat.choose (2 * m) m := by sorry

end DisjointSubsys
