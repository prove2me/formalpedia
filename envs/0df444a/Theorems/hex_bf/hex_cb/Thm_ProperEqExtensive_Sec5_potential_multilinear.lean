-- Prove2me | Theorems.hex_bf.hex_cb.Thm_ProperEqExtensive_Sec5_potential_multilinear
-- name    : ProperEqExtensive.Sec5.potential_multilinear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:53.088272+00:00
-- url     : https://prove2.me/theorems/bfcbd5de-fd43-5479-a893-8340d2d9d467
-- title:
--   Exact potentials extend to unnormalized mixed weights
-- statement:
--   The exact-potential identity extends from pure profiles to arbitrary (unnormalized) weight profiles, provided the deviating player's total weight is unchanged.
--
--   Let $G$ be a finite normal-form game with players $\iota$, pure-strategy sets $S_j$, utilities $u_j$, and an exact potential $\Phi$:
--
--   $$
--   u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)\qquad\text{for all } i,\ s,\ a .
--   $$
--
--   For real weights $w_j:S_j\to\mathbb R$ (not necessarily nonnegative or normalized), write
--
--   $$
--   \bar u_i(w)=\sum_{s}\Big(\prod_j w_j(s_j)\Big)u_i(s),\qquad \bar\Phi(w)=\sum_{s}\Big(\prod_j w_j(s_j)\Big)\Phi(s)
--   $$
--
--   for the multilinear extensions. **Claim.** If $v:S_i\to\mathbb R$ has the same total weight as $w_i$, $\sum_c v(c)=\sum_c w_i(c)$, then
--
--   $$
--   \bar u_i(v,w_{-i})-\bar u_i(w)=\bar\Phi(v,w_{-i})-\bar\Phi(w).
--   $$
--
--   In particular $\bar\Phi$ is an exact potential for the mixed extension. It also remains one for *unnormalized* symbolic strategies whose total weight $\sum_k\epsilon^k$ is the same for every candidate. This holds for the geometric perturbations of Kohlberg–Mertens rankings and for the plan-mixture perturbations of the sequence form. The identity lets symbolic local search compare polynomials in $\epsilon$ without dividing by normalizers, in the setting of Theorem 5.7(3).
--
--   **Formalization Note** $\bar u_i$ is `NFGame.expUtil`, applied to arbitrary weight functions.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7(3) (PDF p. 18), potential games as in Anagnostides et al., arXiv:2511.03968, Definition 2.1 and Lemma 3.1 (multilinear potential).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem potential_multilinear {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (i : ι) (w : ∀ j, S j → ℝ) (v : S i → ℝ) (hv : ∑ c, v c = ∑ c, w i c) :
    G.expUtil i (Function.update w i v) - G.expUtil i w =
      (∑ s : (∀ j, S j), (∏ j, Function.update w i v j (s j)) * Φ s) -
        ∑ s : (∀ j, S j), (∏ j, w j (s j)) * Φ s := by sorry

end ProperEqExtensive.Sec5
