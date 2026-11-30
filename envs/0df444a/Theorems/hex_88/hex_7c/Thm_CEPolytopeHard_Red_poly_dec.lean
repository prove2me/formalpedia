-- Prove2me | Theorems.hex_88.hex_7c.Thm_CEPolytopeHard_Red_poly_dec
-- name    : CEPolytopeHard.Red.poly_dec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:06.903241+00:00
-- url     : https://prove2.me/theorems/887c7698-c42c-597e-b46e-cea955916107
-- title:
--   The answer map and the prefix maps of Theorem 4 are polynomial-time computable
-- statement:
--   For rational $\tau,\gamma$ and naturals $n_0,A$:
--   1. the prefix map $s\mapsto 1^{A|s|}0s$ is polynomial-time computable;
--   2. the prefix map $s\mapsto 1^{A(\lceil\log_2(|s|+1)\rceil+1)}0s$ is polynomial-time computable;
--   3. the answer map `decodePair`, which searches the code of a listed distribution for a candidate assignment passing the gcircuit check, is polynomial-time computable on the paired input $s\#t$ of a search reduction.
--
--   These are the polynomial-time parts of the reduction of Theorem 4 other than the construction of the game.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), p.18 ("extracting a fixed point takes time polynomial in the returned support encoding")

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

set_option autoImplicit false

namespace CEPolytopeHard.Red

open CorrelatedAuctionComplexity.Main

/-- **The answer map and the prefix maps of Theorem 4 are polynomial-time computable**
(Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria
Beyond Normal-Form Games*, arXiv:2605.17665, p.18: "extracting a fixed point takes time polynomial
in the returned support encoding"). The prefix maps `s ↦ 1^{A|s|} 0 s` and
`s ↦ 1^{A(⌈log₂(|s|+1)⌉+1)} 0 s` are polynomial-time computable, and the answer map `decodePair`,
read on the paired input `s # t` of a search reduction, is polynomial-time computable. -/
theorem poly_dec (τ γ : ℚ) (n₀ A : ℕ) :
    CookPvsNP.PolyTimeComputable (prefixBy fun n => A * n) ∧
    CookPvsNP.PolyTimeComputable (prefixBy fun n => A * (Nat.clog 2 (n + 1) + 1)) ∧
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
      ∀ s t : List Bool, g (inputAnswer s t) = decodePair τ γ n₀ (s, t) := by sorry

end CEPolytopeHard.Red
