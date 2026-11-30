-- Prove2me | Theorems.hex_a9.hex_85.Thm_BipartiteVRM_Competitive_Proof_step_cases
-- name    : BipartiteVRM.Competitive.Proof.step_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:51.303791+00:00
-- url     : https://prove2.me/theorems/a9859eb2-1adc-47db-8aca-dda35ec68455
-- title:
--   Each VRM step is either output-neutral or a ready augmentation
-- statement:
--   Fix $\gamma>1$, a tie rule, and an input. For every $n$, the transition from state $b_n$ to $b_{n+1}$ either leaves both the offline matching and the output unchanged, or it is an augmentation: there are a request $r$, a server $s$ and an $M$-augmenting path $P$ from $r$ to $s$ in the graph $H$ of inserted items (with $M=M^{\mathrm{OFF}}$ of $b_n$) such that
--
--   $$M^{\mathrm{OFF}}_{n+1}=M\triangle P,\qquad \text{output}_{n+1}=\text{output}_n\,\cdot\,(r,s,t_{n+1}),$$
--
--   and the readiness inequality (3.4) holds with the true time-augmented distance $D$:
--
--   $$\varphi_M(P)=\gamma D(P\setminus M)-D(P\cap M)\le\gamma\,(t_{n+1}-a_r),$$
--
--   where $t_{n+1}$ is the clock of $b_{n+1}$. This is the per-augmentation input to the proof of Lemma 4.1.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §3.2–§3.4, readiness rule (3.2), Event AU, and inequality (3.4)

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem step_cases {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    ((state I γ tie (n + 1)).off = (state I γ tie n).off ∧
      (state I γ tie (n + 1)).output = (state I γ tie n).output) ∨
    ∃ (r s : ℕ) (P : List Vertex),
      Augmenting (state I γ tie n).inserted (state I γ tie n).off r P ∧
      terminal P = some s ∧
      (state I γ tie (n + 1)).off = augment (state I γ tie n).off P ∧
      (state I γ tie (n + 1)).output =
        (state I γ tie n).output ++ [⟨r, s, (state I γ tie (n + 1)).clock⟩] ∧
      netCost (edgeDistance I) γ (state I γ tie n).off P ≤
        γ * ((state I γ tie (n + 1)).clock - I.arrival (.inl r)) := by sorry

end BipartiteVRM.Competitive.Proof
