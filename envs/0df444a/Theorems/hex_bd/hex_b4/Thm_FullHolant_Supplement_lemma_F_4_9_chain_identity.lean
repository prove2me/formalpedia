-- Prove2me | Theorems.hex_bd.hex_b4.Thm_FullHolant_Supplement_lemma_F_4_9_chain_identity
-- name    : FullHolant.Supplement.lemma_F_4_9_chain_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:39:10.818727+00:00
-- url     : https://prove2.me/theorems/bdb440ac-2da5-55e3-826c-7ad97cd84ad1
-- title:
--   Lemma F.4.9 — a chain of $k$ gadget copies realizes $\rho^k g(P_k)\prod_i h(Y_i)$, and $Z(\Omega') = \rho^k Z(J) Z(\Omega)$
-- statement:
--   Let $\alpha$ be the finite set of assignments to an ordered block of $r$ edges, and $\beta$ the set of assignments to an ordered block of $s$ edges. Let $g : \alpha \to \mathbb C$ and $h : \beta \to \mathbb C$ be signatures, $\rho \in \mathbb C$, and let $C(A, P, Y)$ be a gadget with blocks $A, P \in \alpha$ and $Y \in \beta$. Assume that connecting $g$ to $A$ realizes $\rho\, g(P)\, h(Y)$:
--   $$\sum_{A} g(A)\, C(A, P, Y) = \rho\, g(P)\, h(Y).$$
--   Let $\mathrm{chain}_k(P, Y_1, \dots, Y_k)$ be the chain of $k$ copies of $C$ that starts with one $g$-vertex and joins each block $P_i$ to $A_{i+1}$. That is, $\mathrm{chain}_0(P) = g(P)$ and
--   $$\mathrm{chain}_{k+1}(P, Y_1, \dots, Y_{k+1}) = \sum_{Q} \mathrm{chain}_k(Q, Y_1, \dots, Y_k)\, C(Q, P, Y_{k+1}).$$
--   Then:
--
--   1. **Chain identity.** For every $k \ge 0$,
--   $$\mathrm{chain}_k(P, Y_1, \dots, Y_k) = \rho^k\, g(P) \prod_{i=1}^k h(Y_i).$$
--   2. **Partition-function identity.** For every closing network $J^\circ : \alpha \to \mathbb C$ (the instance $J$ with its $g$-vertex removed) and every network $\Omega^\circ$ on the $k$ boundary blocks,
--   $$\sum_{Y} \Omega^\circ(Y) \sum_{P} J^\circ(P)\, \mathrm{chain}_k(P, Y) = \rho^k \Bigl(\sum_P J^\circ(P)\, g(P)\Bigr) \sum_{Y} \Omega^\circ(Y) \prod_{i=1}^k h(Y_i).$$
--   That is, $Z(\Omega') = \rho^k Z(J) Z(\Omega)$.
--
--   Lemma F.4.9 uses this to replace the $k$ occurrences of $h$ in an input $\Omega$ by a chain carrying a single $g$-vertex. Dividing by the known nonzero scalar $\rho^k Z(J)$ recovers $Z(\Omega)$, which reduces $\mathrm{Holant}(\mathcal F, h)$ to the single-occurrence problem.
--
--   **Formalization Note.** The chain is a function `chain k P Y` with $Y : \mathrm{Fin}\, k \to \beta$, specified by the recursion hypotheses. Block assignments are abstract finite types. Edge connections are sums over shared block assignments, as for the equality kernel $=_2$; for $X$-connections, absorb the bit flip into $C$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.4.9 (Single-occurrence replication), hypothesis 2 ('Connecting one g-vertex coordinatewise to A realizes ρ g(P) h(Y) ... a chain of k copies, beginning with one g-vertex, contains exactly that one g-vertex and realizes ρ^k g(P_k) ∏_{i=1}^k h(Y_i)') and proof ('the two tensor identities give Z(Ω′) = ρ^k Z(J) Z(Ω)'), pp.F-16–F-17 (PDF pp.34–35), Figure F.1.

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_4_9_chain_identity {α β : Type} [Fintype α] [Fintype β]
    (g : α → ℂ) (h : β → ℂ) (C : α → α → β → ℂ) (ρ : ℂ)
    (hC : ∀ (p : α) (y : β), ∑ a : α, g a * C a p y = ρ * g p * h y)
    (chain : (k : ℕ) → α → (Fin k → β) → ℂ)
    (h0 : ∀ (p : α) (Y : Fin 0 → β), chain 0 p Y = g p)
    (hS : ∀ (k : ℕ) (p : α) (Y : Fin (k + 1) → β),
      chain (k + 1) p Y = ∑ q : α, chain k q (Fin.init Y) * C q p (Y (Fin.last k))) :
    (∀ (k : ℕ) (p : α) (Y : Fin k → β), chain k p Y = ρ ^ k * g p * ∏ i, h (Y i)) ∧
    (∀ (k : ℕ) (J : α → ℂ) (Ω : (Fin k → β) → ℂ),
      ∑ Y : Fin k → β, Ω Y * ∑ p : α, J p * chain k p Y =
        ρ ^ k * (∑ p : α, J p * g p) * ∑ Y : Fin k → β, Ω Y * ∏ i, h (Y i)) := by sorry

end FullHolant.Supplement
