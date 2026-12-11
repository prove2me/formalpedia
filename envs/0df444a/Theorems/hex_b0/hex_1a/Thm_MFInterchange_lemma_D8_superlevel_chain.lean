-- Prove2me | Theorems.hex_b0.hex_1a.Thm_MFInterchange_lemma_D8_superlevel_chain
-- name    : MFInterchange.lemma_D8_superlevel_chain
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:13:05.423663+00:00
-- url     : https://prove2.me/theorems/b01a630d-b417-5972-b82a-90cb819f9eea
-- title:
--   Superlevel-set chains to the unique local maximizer of the free energy
-- statement:
--   Let $F_\beta$ be the interchange free energy on the ordered simplex $\Delta^\downarrow_d$ and suppose $m$ is its only local maximizer. Then for every $y\in\Delta^\downarrow_d$ and $\varepsilon,\delta>0$ there is a finite chain $y=a_0,a_1,\dots,a_k=m$ in $\Delta^\downarrow_d$ with
--   $$\|a_{j}-a_{j+1}\|_1<\delta,\qquad F_\beta(a_j)>F_\beta(y)-\varepsilon\quad(0\le j\le k).$$
--   This is a mountain-pass type connectivity statement. Proof idea: the connected component $U$ of the relatively open superlevel set $\{F_\beta>F_\beta(y)-\varepsilon\}$ containing $y$ is relatively open (convexity of $\Delta^\downarrow_d$); the maximum of $F_\beta$ over the compact closure of $U$ lies in $U$ and is a local maximizer, hence equals $m$; connectedness then yields $\delta$-chains.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- Mountain-pass connectivity of superlevel sets: if `m` is the only local maximizer of `F_β`
on `Δ↓_d`, then every `y ∈ Δ↓_d` is joined to `m` by a chain of points of `Δ↓_d` with consecutive
`ℓ¹`-distances `< δ`, along which `F_β > F_β(y) − ε`. -/
theorem lemma_D8_superlevel_chain (d : ℕ) (β : ℝ) (m : Fin d → ℝ)
    (huniq : ∀ p ∈ localMaxSet d β, p = m) (y : Fin d → ℝ) (hy : y ∈ orderedSimplex d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Relation.ReflTransGen (fun a b : Fin d → ℝ => a ∈ orderedSimplex d ∧ b ∈ orderedSimplex d ∧
      Fβ β y - ε < Fβ β a ∧ Fβ β y - ε < Fβ β b ∧ ∑ j, |a j - b j| < δ) y m := by sorry

end MFInterchange
