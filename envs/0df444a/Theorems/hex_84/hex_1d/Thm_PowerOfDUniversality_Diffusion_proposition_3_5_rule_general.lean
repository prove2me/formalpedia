-- Prove2me | Theorems.hex_84.hex_1d.Thm_PowerOfDUniversality_Diffusion_proposition_3_5_rule_general
-- name    : PowerOfDUniversality.Diffusion.proposition_3_5_rule_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:58:29.665332+00:00
-- url     : https://prove2.me/theorems/841db11d-a348-5300-8637-0ab4b11bfaa4
-- title:
--   Proposition 3.5, different initial states: $\|Q^{(1)}(n)-Q^{(2)}(n)\|_1\le\|Q^{(1)}(0)-Q^{(2)}(0)\|_1+2\Delta_n$
-- statement:
--   Consider two systems with $N$ servers and buffer $b$ that are **S-coupled**: they are driven by the same uniformized clock and the same sequence of marks $M_1,M_2,\dots$, but they may start from **different** occupancy vectors $Q^{(1)}(0)$ and $Q^{(2)}(0)$. The first system routes an arrival with mark $m$ to the ordered position $\mathrm{pos}_1(m)$, the second to $\mathrm{pos}_2(m)$; a departure mark at ordered position $k$ acts on the $k$-th ordered server in both systems. Assume that among the first $n$ events every arrival is routed to a position in $\{1,\dots,N\}$ by both rules and every departure is at a position in $\{1,\dots,N\}$.
--
--   Let $Q^{(1)}(n)$ and $Q^{(2)}(n)$ be the occupancy vectors after the first $n$ events, and let $\Delta_n$ be the number of arrivals among these events at which the two systems differ in decision, i.e. $\mathrm{pos}_1(M_r)\ne\mathrm{pos}_2(M_r)$. Then
--
--   $$\sum_{i\ge 0}\bigl|Q^{(1)}_i(n)-Q^{(2)}_i(n)\bigr|\;\le\;\sum_{i\ge 0}\bigl|Q^{(1)}_i(0)-Q^{(2)}_i(0)\bigr|+2\,\Delta_n .$$
--
--   The paper states Proposition 3.5 for a common initial state, where the first term vanishes; its inductive proof shows that an event at which the two systems agree in decision does not increase the left-hand side, and an event at which they disagree increases it by at most $2$. That argument gives exactly this version with arbitrary initial states. In particular, with identical rules ($\Delta_n=0$) the S-coupled dynamics are nonexpansive in $\ell_1$, which controls the effect of perturbing the initial state (e.g. clamping $Q_i(0)$ to $\min(Q_i(0),N-n)$ in Claim (i) of the proof of Proposition 5.1).
--
--   **Formalization Note** The distance is computed in $[0,\infty]$; for occupancy states it is finite.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 14, Proposition 3.5, inequality (3.11), and its proof (generalized to different initial states)

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Proposition 3.5 from different initial states** (Mukherjee, Borst, van Leeuwaarden &
Whiting, arXiv:1612.00723v2, p. 14, Proposition 3.5 and its inductive proof). Two S-coupled
systems with `N` servers and buffer `b` run the mark-based dispatch rules `pos₁`, `pos₂` on the
same marks `M`, from occupancy states `Q₁`, `Q₂`. If every arrival among the first `n` events is
sent to positions in `{1, …, N}` by both rules and every departure is at a position in
`{1, …, N}`, then after `n` events the `ℓ₁` distance is at most the initial `ℓ₁` distance plus
`2 Δ`, where `Δ` is the number of arrivals among the first `n` events at which the two systems
differ in decision. -/
theorem proposition_3_5_rule_general (N : ℕ) (b : ℕ∞) (pos₁ pos₂ : Mark → ℕ) (Q₁ Q₂ : ℕ → ℕ)
    (hQ₁ : IsOccupancy N b Q₁) (hQ₂ : IsOccupancy N b Q₂) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ pos₁ (M r) ∧ pos₁ (M r) ≤ N ∧
        1 ≤ pos₂ (M r) ∧ pos₂ (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)) :
    PowerOfDUniversality.Fluid.l1dist (fun i => (stateAfterRule b N pos₁ Q₁ M n i : ℝ))
        (fun i => (stateAfterRule b N pos₂ Q₂ M n i : ℝ)) ≤
      PowerOfDUniversality.Fluid.l1dist (fun i => (Q₁ i : ℝ)) (fun i => (Q₂ i : ℝ)) +
      2 * (((Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r))).card : ℝ≥0∞) := by sorry

end PowerOfDUniversality.Diffusion
