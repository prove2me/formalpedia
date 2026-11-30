-- Prove2me | Theorems.hex_50.hex_c1.Thm_EarlyStoppingEIG_Exact_lemma_16
-- name    : EarlyStoppingEIG.Exact.lemma_16
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-11-10T07:59:50.655263+00:00
-- url     : https://prove2.me/theorems/50c151df-5e9c-498c-9963-cb70d2678608
-- title:
--   Lemma 16 — Consistency of observed signed messages (corrected: round-one halt when t=0)
-- statement:
--   Let $n,t\in\mathbb N$ satisfy $2t<n$, let $s$ be any designated sender, let its private input be binary, and consider any legal synchronous execution with authenticated channels, plain PKI and ideal signatures. Corruptions are strongly adaptive, may delete pending messages of newly corrupted parties, and obey the threshold $t$. A party is honest if it is never corrupted.
--
--   Here $3\le r<t+1$ is the first honest termination round, $p$ is honest and halts in $r$, and $S$ is a cover accepted at $p$, with $p\notin S$ and $|S|\le r-2$, as in the preamble on page 27. The earliest-termination context implies all honest parties send through round $r$; this is not assumed as a proof lemma.
--
--   For each $j\notin S$, every valid signed round-$u$ message of $j$ observed by $p$ through round $r$ is exactly its direct receipt for that round:
--   $$m_j^{(u)}\text{ observed by }p\implies m_{j\to p}^{(u)}=m_j^{(u)}.$$
--   The equality also rules out observing such a message when the direct receipt was absent.
--
--   Differences from the source:
--   - correction: the printed protocol has no round-one output or halt branch when t=0 → ΠBB outputs the sender bit and halts at the end of round one when t=0, and retains the printed rules for t>0; reason: n=2,t=f=0,input 1,all honest satisfies every source assumption but the printed rounds 2 through t+1 are empty, so nobody halts; the added branch is the minimal documented correction
--   - encoding: named parties, binary inputs, ideal signatures, local receipts and synchronous adaptive executions → Fin n, Bool, symbolic signed finite terms, optional exact receipts, and finite ordered action traces per round; reason: these represent the same source objects; corruption reveals only current keys and memory, deletion acts on pending packets, and local transitions have no access to F, f or another party’s private input
--   - reading: one valid direct receipt per party and round, with malformed reports ignored → ignore ill-formed signed reports and retain the first valid channel message in delivery order; reason: the source stores a single exact receipt; arbitrary delivery order permits any valid choice by a Byzantine sender without restricting its wire behavior
--   - generalization: a computationally bounded Byzantine adversary using ideal signatures → any finite sequence of derivable Byzantine actions per round under the same ideal authentication rule, without a computation bound; reason: every source execution is admitted, and no quantitative computation or communication claim is made; the assertions concern only the resulting authenticated traces
-- source:
--   Giovanni Deligios, Fatima Elsheimy, Simon Holmgaard Kamp, Ivana Klasovitá, Charalampos Papamanthou, Chen-Da Liu-Zhang, Julian Loss, STOC 2027 submission #196 (October 2026), Lemma 16, printed/PDF p.27; §§2–4, pp.15–31; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/196.pdf

import Definitions.hex_26.hex_8f.Def_EarlyStoppingEIG_Exact_StatementContext

namespace EarlyStoppingEIG.Exact

/-- Lemma 16, Deligios et al., STOC 2027 submission #196
(October 2026), printed/PDF p.27.
This statement concerns the concrete operational execution and local subroutines
of Sections 2–4, not a correctness certificate supplied as a hypothesis. -/
theorem lemma_16 (P : Parameters) (input : Bool) (E : Execution P)
    (run : IsExecution P input E)
    (p : Party P) (r : ℕ) (S : Finset (Party P))
    (context : FirstCover P E p r S) (j : Party P) (outside : j ∉ S)
    (u : ℕ) (m : Message P) (lower : 1 ≤ u) (upper : u ≤ r)
    (seen : Seen P ((E.state r).views p) r m) (valid : WellFormed P u j m) :
    ReceiptAt P E p u j = some m := by sorry

end EarlyStoppingEIG.Exact
