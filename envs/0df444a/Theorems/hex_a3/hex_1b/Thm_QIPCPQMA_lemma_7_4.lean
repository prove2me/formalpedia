-- Prove2me | Theorems.hex_a3.hex_1b.Thm_QIPCPQMA_lemma_7_4
-- name    : QIPCPQMA.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:24.412113+00:00
-- url     : https://prove2.me/theorems/a31b2a04-6ca8-5b63-a4da-f9905626a5ee
-- title:
--   Lemma 7.4 — the PCPP test on a superposition (corrected: first bullet)
-- statement:
--   Let $T$ be a PCPP with proximity parameter $\delta$ and soundness error $s$ for the pair language $g(u,e)=1(f(D_P(e))=u)\wedge T_P(e)$, where $D_P$ is a decoder and $T_P$ the codeword test of a classical code $C_P$, and let $S_u=\{e: g(u,e)=1\}$. Let $|\varphi\rangle=\sum\alpha_{o,u,e,b}|o\rangle_{\mathsf O}|u\rangle_{\mathsf U}|e\rangle_{\mathsf E}|b\rangle_{\mathsf B}$ be a state. If $f(D_P(e))=u$ for every $u$ and every $e$ with $\mathrm{dist}(e,S_u)\le\delta$, then
--
--   1. $\displaystyle\Pr[\text{PCPP test accepts}]\le\sum|\alpha_{o,u,e,b}|^2\cdot\max\{s,\ 1(f(D_P(e))=u)\}$;
--   2. $\displaystyle\Pr[\text{PCPP test rejects}]\ge-s+\sum|\alpha_{o,u,e,b}|^2\cdot 1(f(D_P(e))\neq u)$.
--
--   The second bullet is what Lemma 9.5 uses: a prover that reports a value inconsistent with the decoded input is caught with probability almost the weight of such branches.
--
--   Differences from the source:
--   - correction: first bullet: Pr[accept] ≤ max{s, Σ|α|²·1(f(D_P(e)) = u)} → Pr[accept] ≤ Σ|α|²·max{s, 1(f(D_P(e)) = u)}; reason: the printed bound is false (counterexample: s = 1/2, two branches of weight 1/2, one in S_u accepted with probability 1, one far and accepted with probability 1/4, total 5/8 > 1/2); the corrected bound is the penultimate line of the proof (PDF 33)
--   - generalization: C_P a classical error-correcting code of dimension k with decoder D_P and code tester T_P → T_P any predicate on F_2^{l_y} and D_P any map F_2^{l_y} → F_2^k; reason: the proof uses only that T_P(e) = 1 marks codewords; a linear code with its codeword test is a special case
--   - encoding: the PCPP's explicit input is the circuit g_u → the explicit input is u; reason: g is fixed, so g_u is determined by u
--   - encoding: the verifier measures U, E, B and runs the PCPP verifier (Definition 7.3) → Pr[accept] = Σ|α_{o,u,e,b}|²·Pr_ρ[T accepts (u, e, b; ρ)] over l_r uniform random bits; reason: Born rule for a computational-basis measurement of U, E, B
--   - reading: δ-far; dist(e, S_u) ≤ δ → relative Hamming distance > δ from every element of L(u); some element of S_u within relative distance δ; reason: the proof splits on dist(e, S_u) > δ versus ≤ δ
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 30, PDF 33, Lemma 7.4

import Definitions.hex_21.hex_e6.Def_QIPCPQMA_PCPP

namespace QIPCPQMA

open Classical

/-- arXiv:2606.09588v1, Lemma 7.4 (p. 30, PDF 33), first bullet corrected. Let `T` be a PCPP
with proximity `δ` and soundness error `s` for the pair language
`g(u, e) = 1(f(D_P(e)) = u) ∧ T_P(e)`, and let `S_u = {e | g(u, e)}`. Let
`|φ⟩ = ∑ α_{o,u,e,b} |o⟩_O|u⟩_U|e⟩_E|b⟩_B` be a state. If `f(D_P(e)) = u` for every `u` and every
`e` with `dist(e, S_u) ≤ δ`, then
* `Pr[PCPP test accepts] ≤ ∑ |α_{o,u,e,b}|² · max{s, 1(f(D_P(e)) = u)}` (corrected; the printed
  bound `max{s, ∑ |α|² 1(f(D_P(e)) = u)}` is false), and
* `Pr[PCPP test rejects] ≥ −s + ∑ |α_{o,u,e,b}|² · 1(f(D_P(e)) ≠ u)`. -/
theorem lemma_7_4 {O : Type*} [Fintype O] {lx ly lw lr k : ℕ} (TP : F2Vec ly → Prop)
    (DP : F2Vec ly → F2Vec k) (f : F2Vec k → F2Vec lx)
    (T : PCPPVerifier (F2Vec lx) ly lw lr) (δ s : ℝ)
    (hT : IsPCPP T (fun u e => f (DP e) = u ∧ TP e) δ s)
    (hcond : ∀ u e, (∃ z, (f (DP z) = u ∧ TP z) ∧ relDist e z ≤ δ) → f (DP e) = u)
    (α : O × F2Vec lx × F2Vec ly × F2Vec lw → ℂ) (hα : nsq α = 1) :
    pcppAccept T α ≤
        ∑ q, ‖α q‖ ^ 2 * max s (if f (DP q.2.2.1) = q.2.1 then 1 else 0) ∧
      -s + ∑ q, ‖α q‖ ^ 2 * (if f (DP q.2.2.1) ≠ q.2.1 then 1 else 0) ≤ pcppReject T α := by sorry

end QIPCPQMA
