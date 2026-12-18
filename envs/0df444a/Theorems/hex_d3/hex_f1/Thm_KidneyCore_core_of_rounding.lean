-- Prove2me | Theorems.hex_d3.hex_f1.Thm_KidneyCore_core_of_rounding
-- name    : KidneyCore.core_of_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:01.154865+00:00
-- url     : https://prove2.me/theorems/d3f1513d-13c5-590e-8baa-1c2634c0e2af
-- title:
--   Rounding with deficit $d$ gives a $d$-supplemented core exchange
-- statement:
--   Let $y$ be a fractional exchange in a finite partition exchange economy with the rounding property of Lemma 2: every exchange $E^*$ in any supplemented graph $G+V^0$ with
--
--   $$u_i(E^*)\ \ge\ b_i:=\Big\lfloor \sum_{c\in\mathcal C_\Delta}\gamma^i_c\,y_c\Big\rfloor\qquad(i\in N)$$
--
--   belongs to the $V^0$-supplemented core. If $E$ is an integral exchange of the original graph $G$ whose aggregate positive deficit satisfies
--
--   $$\sum_{i\in N}\big(b_i-u_i(E)\big)^+\ \le\ d,$$
--
--   then the $d$-supplemented core is nonempty.
--
--   This formalizes the supplementation step used in the proofs of Theorems 2, 4 and 7: one additional compatible altruistic donor restores each unit of organizational deficit, by forming a two-cycle with an uncovered patient of the deficient organization (such patients exist because $b_i\le|U^i|$ for a feasible $y$).
--
--   **Formalization Note** The added donors are `Fin k` with designer-chosen out-arcs; the deficit is `aggregateDeficit`, and $b_i$ is `y.utilityFloor E i`.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, proof of Theorem 2, p. 14 ("with ν(G) additional donors, we can guarantee ... u_i(E*) ≥ ⌊y*(E(U_i))⌋"); proof of Theorem 7, p. 47 ("one additional compatible altruistic donor suffices to restore each remaining unit of organizational utility deficit").

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

namespace KidneyCore

theorem core_of_rounding {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (y : FractionalExchange E.graph) (hy : y.IsFeasible)
    (hcore : ∀ (k : ℕ) (A : Augmentation (D := Fin k) E) (X : Exchange A.graph),
        (∀ i, y.utilityFloor E i ≤ augmentedUtility E A X i) → InSupplementedCore E A X)
    (X : Exchange E.graph) (d : ℕ)
    (hX : aggregateDeficit E (y.utilityFloor E) X ≤ d) :
    HasSupplementedCoreAtMost E d := by sorry

end KidneyCore
