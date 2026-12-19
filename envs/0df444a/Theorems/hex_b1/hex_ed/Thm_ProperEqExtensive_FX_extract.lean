-- Prove2me | Theorems.hex_b1.hex_ed.Thm_ProperEqExtensive_FX_extract
-- name    : ProperEqExtensive.FX.extract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:51:42.880123+00:00
-- url     : https://prove2.me/theorems/b1ed9aef-5ad3-57ec-aedc-0e0db14ad284
-- title:
--   FIXP$_a$ reduction: polynomial-time 1-Lipschitz profile extraction
-- statement:
--   This is the polynomial-time decoding step of the FIXP$_a$ reduction in part (1) of Theorem 5.7.
--
--   **Claim.** There is a polynomial-time computable map $P'$ with the following property. Let $\Gamma$ be an extensive-form game, $\delta$ a rational, $N\ge\dim\Gamma+1$, and $x\in\mathbb Q^N$. Given the pair consisting of $\langle\Gamma\rangle\langle\delta\rangle$ and the code of $x$, the map $P'$ outputs the code of a rational profile $x_q$ of $\Gamma$ such that, for every $x^\star\in\mathbb R^N$,
--   $$
--   \big\|x_q-\mathrm{prof}(x^\star)\big\|_2\le\|x-x^\star\|_2 ,
--   $$
--   where $\mathrm{prof}(x^\star)$ is the profile read from coordinates $1,\dots,\dim\Gamma$ of $x^\star$.
--
--   The intended map takes $x_q[i][\sigma]=x[1+\mathrm{off}_i+\sigma]$, so it is a coordinate projection and hence $1$-Lipschitz. A $\delta'$-near fixed point returned by the FIXP$_a$ oracle is thereby turned into a profile within $\delta'$ of the fixed point's profile.
--
--   **Formalization Note** The output must be exactly `Γ.encProfile xq`. The input is the alphabet-tagged pair `pairCode` of the original instance and the oracle's answer, as in the definition of `SearchReduces`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.1 search-problem reductions (PDF p. 8) and proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.FX

open ProperEqExtensive

theorem extract : ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧
    ∀ (Γ : EFG) (δ : ℚ) (N : ℕ) (x : Fin N → ℚ), Γ.dim + 1 ≤ N →
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
        P' (pairCode (Γ.enc ++ encRat δ) (encRatVec x)) = Γ.encProfile xq ∧
        ∀ xs : Fin N → ℝ, Γ.profDist (Γ.ofRat xq) (Γ.unflat (Circuit.extend xs)) ≤
          eucDist (fun k => (x k : ℝ)) xs := by sorry

end ProperEqExtensive.FX
