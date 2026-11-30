-- Prove2me | Theorems.hex_62.hex_54.Thm_RobustOpt2009_RobustMDP_RobustDP_pushforward_rows
-- name    : RobustOpt2009.RobustMDP.RobustDP.pushforward_rows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:20:26.012284+00:00
-- url     : https://prove2.me/theorems/62549dee-ca3d-5396-a8e6-c3f7234593df
-- title:
--   Pushforward of uncertainty sets: admissibility and reduced inner maximum
-- statement:
--   Pushing uncertainty sets forward from a small "uncertain component" to the full state space preserves admissibility. The inner maximization of the robust Bellman recursion (13.3.1) can then be carried out on the small space.
--
--   Let $e:\{1,\dots,r\}\to\{1,\dots,n\}$ be any map, and push a vector $w\in\mathbb R^r$ forward to $\mathbb R^n$ by
--
--   $$
--   (e_\#w)(j)=\sum_{s:\ e(s)=j}w(s).
--   $$
--
--   Let $W\subseteq\mathbb R^r$ and $v\in\mathbb R^n$. Then:
--
--   1. **Reduced inner maximum:**
--   $$
--   \sup_{p\in e_\#W}\ \sum_{j=1}^np(j)v(j)\ =\ \sup_{w\in W}\ \sum_{s=1}^rw(s)\,v(e(s));
--   $$
--   2. if $W$ is nonempty, so is $e_\#W$;
--   3. if $W\subseteq\Delta_r$, then $e_\#W\subseteq\Delta_n$;
--   4. if $W$ is closed and $W\subseteq\Delta_r$, then $e_\#W$ is closed.
--
--   This is the modelling step behind the flight example (Example 13.1.1 continued). There the state is a pair (grid point, weather state), so $n=254$. The plane's next position is determined by its action, while nature only chooses the weather transition from an interval set $W$ on $r=2$ points. The map $e$ sends weather $s'$ to the state (next position, $s'$). By items 2–4, the resulting uncertainty sets $\mathcal P^a_{ti}=e_\#W$ meet the standing assumptions of Section 13.2.1. By item 1, each of the $mn$ inner maximizations in (13.3.1) is a 2-dimensional problem.
--
--   **Formalization Note.** $e_\#$ is written `push` and introduced by `let`. No injectivity of $e$ is needed.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3.1 'Tractability Issues' and Example 13.1.1 continued (state = grid point x weather, weather uncertainty box U), pp. 351-353; standing assumptions of Section 13.2.1, p. 348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem pushforward_rows {n r : ℕ} (e : Fin r → Fin n) (W : Set (Fin r → ℝ)) (v : Fin n → ℝ) :
    let push : (Fin r → ℝ) → Fin n → ℝ := fun w j => ∑ s, if e s = j then w s else 0
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' (push '' W)) =
        sSup ((fun w : Fin r → ℝ => ∑ s, w s * v (e s)) '' W) ∧
      (W.Nonempty → (push '' W).Nonempty) ∧
      (W ⊆ stdSimplex ℝ (Fin r) → push '' W ⊆ stdSimplex ℝ (Fin n)) ∧
      (IsClosed W → W ⊆ stdSimplex ℝ (Fin r) → IsClosed (push '' W)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
