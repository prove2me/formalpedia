-- Prove2me | Theorems.hex_d4.hex_68.Thm_ProperEqExtensive_T57_pe_one_player_polytime
-- name    : ProperEqExtensive.T57.pe_one_player_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:45:33.334826+00:00
-- url     : https://prove2.me/theorems/d468f775-8a20-594c-8da3-582345bd9ec7
-- title:
--   Proper equilibria of one-player extensive-form games are computable in polynomial time
-- statement:
--   This shows that in one-player extensive-form games a proper equilibrium can be computed exactly in polynomial time. This is the degenerate case of Theorem 5.7, where all the complexity classes involved collapse to P.
--
--   **Claim.** There is a polynomial-time computable map $P$ on bit strings with the following property. Let $\Gamma$ be a one-player extensive-form game ($n=1$) in sequence form, with code $\langle\Gamma\rangle$, and let $r$ be an arbitrary bit string, such as the code of a precision $\delta$. Then $P(\langle\Gamma\rangle r)$ is the code of a rational strategy $x_q$ of $\Gamma$ that is an exact normal-form proper equilibrium of $\Gamma$.
--
--   The construction rests on the dynamic program for the values
--   $$
--   u^*(\sigma)=\max\{\langle u,y\rangle : y\in X,\ y[\sigma]=1\}
--   $$
--   of LP (3), which proceeds bottom-up over the decision tree. At every decision point it selects an action $a$ with $u^*(a)=u^*(p_j)$, and it outputs the pure strategy that plays these actions. Every sequence this strategy plays has $u^*(\sigma)=u^*(\varnothing)$. A strategy supported on such sequences is sequentially proper, and hence normal-form proper by Theorem 4.2.
--
--   Consequently, near-proper equilibrium of one-player games trivially lies in FIXP$_a$, PPAD, PLS and CLS, which is all four parts of Theorem 5.7 in this case. In contrast, by Theorem 3.2 the full Kohlberg–Mertens best response, a distribution over pure strategies, is #P-hard already in Bayesian games.
--
--   **Formalization Note** The machine model is `CookPvsNP.PolyTimeComputable`. The output is exactly `Γ.encProfile xq`, and properness is `Γ.IsNFProperEqPoint (Γ.ofRat xq)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), LP (3) (PDF p. 9), Theorem 4.2 (PDF p. 12), Theorem 5.7 (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem pe_one_player_polytime : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ (Γ : EFG), Γ.n = 1 → ∀ (r : List Bool), ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
      P (Γ.enc ++ r) = Γ.encProfile xq ∧ Γ.IsNFProperEqPoint (Γ.ofRat xq) := by sorry

end ProperEqExtensive.T57
