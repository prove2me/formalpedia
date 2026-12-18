-- Prove2me | Theorems.hex_a8.hex_45.Thm_ProperEqExtensive_PPADRed_extract
-- name    : ProperEqExtensive.PPADRed.extract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:51.379827+00:00
-- url     : https://prove2.me/theorems/a845db1e-6d08-5f5d-955a-30bcea05e36b
-- title:
--   Theorem 5.7 (2), extraction: from an ε̂-sequentially proper equilibrium to an exact proper equilibrium
-- statement:
--   There is a polynomial-time algorithm that, given a polymatrix extensive-form game $\Gamma$ and any rational vector $z$ whose coordinates $1,\dots,d$ form an $\hat\varepsilon(\Gamma)$-sequentially proper equilibrium $x$ of $\Gamma$ in the LP (4) convention (with $\hat\varepsilon(\Gamma) = 2^{-(|\langle\Gamma\rangle|+10)^6}$), outputs an exact rational normal-form proper equilibrium $x^*$ of $\Gamma$.
--
--   As the paper explains, $\hat\varepsilon$ is far too large for $x$ itself to be close to a proper equilibrium in general, but it is small enough that the combinatorial structure of $x$ determines a family of $\varepsilon$-sequentially proper equilibria for all $\varepsilon \in (0,\hat\varepsilon]$, whose limit as $\varepsilon \to 0^+$ is the exact proper equilibrium (this is the role of Lemma 5.3).
--
--   **Formalization Note** Polynomial time is in the sense of the mission's definitions (one-tape Turing machines, `CookPvsNP.PolyTimeComputable`).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (2), proof paragraph on p. 15 (PDF p. 17), with Lemmas 5.3 and 5.5

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem extract :
    ∃ P' : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable P' ∧
      ∀ Γ : EFG, Γ.IsPolymatrix → ∀ (N : ℕ) (z : Fin N → ℚ),
        Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend fun k => (z k : ℝ))) →
        ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
          P' (pairCode Γ.enc (encRatVec z)) = Γ.encProfile x ∧ Γ.IsNFProperEqPoint (Γ.ofRat x) := by sorry

end ProperEqExtensive.PPADRed
