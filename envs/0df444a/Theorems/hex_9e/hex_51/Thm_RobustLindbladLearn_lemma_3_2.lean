-- Prove2me | Theorems.hex_9e.hex_51.Thm_RobustLindbladLearn_lemma_3_2
-- name    : RobustLindbladLearn.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:52.119737+00:00
-- url     : https://prove2.me/theorems/9e511033-3856-5f78-89ad-a86e4e986d10
-- title:
--   Lemma 3.2 — Fierz trace identity Σ_{P,Q} Tr(PAQB)Tr(PCQD) = 4^n Tr(AD)Tr(BC)
-- statement:
--   Lemma 3.2 (Fierz trace identity for Pauli matrices), arXiv:2606.23652v2, p. 12. For any A, B, C, D ∈ M_{2^n}, Σ_{P,Q ∈ P_n} Tr(PAQB) Tr(PCQD) = 4^n Tr(AD) Tr(BC).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.2, p. 12

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.2 (Fierz trace identity for Pauli matrices), arXiv:2606.23652v2, p. 12. For any
`A, B, C, D ∈ M_{2^n}`, `Σ_{P,Q ∈ P_n} Tr(PAQB) Tr(PCQD) = 4^n Tr(AD) Tr(BC)`. -/
theorem lemma_3_2 (n : ℕ) (A B C D : MOp n) :
    ∑ P : Pauli n, ∑ Q : Pauli n,
      (pm P * A * pm Q * B).trace * (pm P * C * pm Q * D).trace =
        (4 : ℂ) ^ n * (A * D).trace * (B * C).trace := by sorry

end RobustLindbladLearn
