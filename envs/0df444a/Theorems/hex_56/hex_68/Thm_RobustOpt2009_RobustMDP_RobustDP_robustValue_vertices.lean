-- Prove2me | Theorems.hex_56.hex_68.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_vertices
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_vertices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:10.734993+00:00
-- url     : https://prove2.me/theorems/56681003-d172-41c6-9543-b1298ceb56ab
-- title:
--   Robust Bellman recursion over polytopes $\mathrm{conv}\,F$ = finite max over vertices
-- statement:
--   For polytopic uncertainty sets, the robust Bellman recursion only needs a finite maximum over the vertices.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Suppose that every uncertainty set is the convex hull of a finite nonempty set of transition rows:
--
--   $$
--   \mathcal P_t(i,a)=\operatorname{conv}F_t(i,a),\qquad F_t(i,a)=\{p^{1},\dots,p^{K}\}\subset\Delta_n .
--   $$
--
--   Then the robust Bellman recursion (13.3.1) takes the form
--
--   $$
--   v_t(i)=\min_{a}\Big(c_t(i,a)+\max_{p\in F_t(i,a)}\sum_j p_j\,v_{t+1}(j)\Big),\qquad t<N,\ i\in\{1,\dots,n\}.
--   $$
--
--   Hence each step of the recursion requires only $|F_t(i,a)|$ inner products per state–action pair. This is a concrete instance of the tractability remark after Theorem 13.3.1: the recursion is unchanged when the sets are replaced by their convex hulls, and it stays tractable whenever these hulls are represented efficiently.
--
--   **Formalization Note.** The vertex sets are `Finset`s, and the finite maximum is `Finset.sup'`. The assumption that the convex hull lies in the simplex is inherited from `Robust.Model.rows_simplex`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3.1 'Tractability Issues', p. 351 (recursion (13.3.1) intact when the sets P^a_ti are extended to their convex hulls; tractable when the convex hulls are represented tractably). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_vertices {n m N : ℕ} (M : Robust.Model n m N)
    (F : Fin N → Fin n → Fin m → Finset (Fin n → ℝ)) (hF : ∀ t i a, (F t i a).Nonempty)
    (hrows : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (t : ℕ) (h : t < N) (i : Fin n) :
    Robust.robustValue M t i =
      ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a +
        (F ⟨t, h⟩ i a).sup' (hF ⟨t, h⟩ i a)
          (fun p => ∑ j, p j * Robust.robustValue M (t + 1) j)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
