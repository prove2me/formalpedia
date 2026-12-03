-- Prove2me | Theorems.hex_71.hex_b4.Thm_HMS_k3_betti_poincare_duality
-- name    : HMS.k3_betti_poincare_duality
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:44:20.1559+00:00
-- url     : https://prove2.me/theorems/71b47450-5948-5226-8ffd-eb4d492a80a0
-- title:
--   The K3 Betti numbers {1, 0, 22, 0, 1} are Poincaré-duality symmetric: b_k = b_{4−k}
-- statement:
--   The Poincare-duality symmetry of the K3 surface's Betti numbers: for every k : Fin 5, k3Betti k = k3Betti (4 - k), i.e. the sequence 1, 0, 22, 0, 1 read backwards equals itself.  Proof route: fin_cases k and evaluate the vector-notation expression in each of the five cases.  This is the symmetry of the diamond's rows that underlies the pi-rotation invariance of the K3 Hodge diamond - the numerical data of the quartic-surface case proved by Seidel.
-- source:
--   Wikipedia, Homological mirror symmetry, https://en.wikipedia.org/wiki/Homological_mirror_symmetry (source of the quoted statements, reproduced verbatim in the definition file) ('In the case of a K3 surface, which is viewed as 2-dimensional Calabi–Yau manifold, since the Betti numbers are {1, 0, 22, 0, 1}'; 'Paul Seidel proved the conjecture in the case of the quartic surface.')

import Mathlib
import Definitions.hex_43.hex_2e.Def_HMS

/-!
The Poincaré-duality symmetry of the K3 surface's Betti numbers: "since the Betti
numbers are {1, 0, 22, 0, 1}", the k-th Betti number equals the (4 − k)-th — the
symmetry of the Hodge diamond's rows that underlies the π-rotation invariance of the
K3 diamond.  The K3 surface is the second landmark case of the conjecture: "Paul
Seidel proved the conjecture in the case of the quartic surface".
-/

namespace HMS

theorem k3_betti_poincare_duality (k : Fin 5) :
    HMS.k3Betti k = HMS.k3Betti ⟨4 - k.val, by have := k.isLt; omega⟩ := by sorry

end HMS
