-- Prove2me | Theorems.hex_7c.hex_f0.Thm_ContiguousCake597_Approximate_MEM_sperner_path_graph
-- name    : ContiguousCake597.Approximate.MEM.sperner_path_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:52.214643+00:00
-- url     : https://prove2.me/theorems/7cf0019a-d62e-5d05-a563-e481c34d90ac
-- title:
--   Directed Sperner path-following graph on the order simplex
-- statement:
--   Let $M\ge1$ and let $\ell$ be a labeling of the grid points of the order simplex $\Delta=\{y: y_0\le\dots\le y_{d-1}\le M\}$ with labels in $\{0,\dots,d\}$. Assume $\ell$ satisfies the Sperner boundary condition: a label $j$ is never placed on a point whose piece $j$ is empty.
--
--   Let $\mathrm{succ}$ and $\mathrm{pred}$ be the door-following successor and predecessor maps on rooms (Kuhn simplices of every level). Then the valid rooms, those carrying a door, form a directed graph of in- and out-degree at most one:
--
--   1. The start room $R_0$ is valid and has no predecessor.
--   2. If $\mathrm{succ}(R)=R'$ for a valid room $R$, then $R'$ is valid and $\mathrm{pred}(R')=R$.
--   3. If $\mathrm{pred}(R)=R'$ for a valid room $R$, then $R'$ is valid and $\mathrm{succ}(R')=R$.
--   4. A valid room without a successor is complete, i.e. a fully labeled $d$-simplex.
--   5. A valid room without a predecessor is $R_0$ or is complete.
--
--   This is the oriented path-following proof of Sperner's lemma. Viewed as an End-of-Line graph, every end of a line other than the start room is a fully labeled simplex.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM

theorem sperner_path_graph {d : ℕ} (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (hM : 1 ≤ M)
    (hB : Boundary M lab) :
    ((R0 d M).Valid M lab ∧ (R0 d M).pred M lab = none) ∧
    (∀ R R' : Room d, R.Valid M lab → R.succ M lab = some R' →
      R'.Valid M lab ∧ R'.pred M lab = some R) ∧
    (∀ R R' : Room d, R.Valid M lab → R.pred M lab = some R' →
      R'.Valid M lab ∧ R'.succ M lab = some R) ∧
    (∀ R : Room d, R.Valid M lab → R.succ M lab = none → R.Complete M lab) ∧
    (∀ R : Room d, R.Valid M lab → R.pred M lab = none → R = R0 d M ∨ R.Complete M lab) := by sorry

end ContiguousCake597.Approximate.MEM
