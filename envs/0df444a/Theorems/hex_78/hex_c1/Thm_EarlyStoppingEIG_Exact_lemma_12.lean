-- Prove2me | Theorems.hex_78.hex_c1.Thm_EarlyStoppingEIG_Exact_lemma_12
-- name    : EarlyStoppingEIG.Exact.lemma_12
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-11-10T07:59:37.606206+00:00
-- url     : https://prove2.me/theorems/78c1c281-7230-4ec7-9435-712f11a376ed
-- title:
--   Lemma 12 — Honest witness and dissemination (corrected: round-one halt when t=0)
-- statement:
--   Let $n,t\in\mathbb N$ satisfy $2t<n$, let $s$ be any designated sender, let its private input be binary, and consider any legal synchronous execution with authenticated channels, plain PKI and ideal signatures. Corruptions are strongly adaptive, may delete pending messages of newly corrupted parties, and obey the threshold $t$. A party is honest if it is never corrupted.
--
--   Let $w$ be an all-faulty EIG path of depth $d<h$, ending at $j$, in honest $i$’s actual output snapshot. Suppose all honest parties are active in round $u+1$, where $2\le u\le d$. If the signed message $m_j^{(u)}$ is retained at this node, then
--   $$\exists k\text{ honest},\quad m_k^{(u+1)}\text{ explicitly acknowledges }m_j^{(u)}.$$
--   In addition, every honest party has received that exact signed message, possibly nested inside this report, by the end of round $u+1$. Both the honest witness and the dissemination conclusion are included.
--
--   Differences from the source:
--   - correction: the printed protocol has no round-one output or halt branch when t=0 → ΠBB outputs the sender bit and halts at the end of round one when t=0, and retains the printed rules for t>0; reason: n=2,t=f=0,input 1,all honest satisfies every source assumption but the printed rounds 2 through t+1 are empty, so nobody halts; the added branch is the minimal documented correction
--   - encoding: named parties, binary inputs, ideal signatures, local receipts and synchronous adaptive executions → Fin n, Bool, symbolic signed finite terms, optional exact receipts, and finite ordered action traces per round; reason: these represent the same source objects; corruption reveals only current keys and memory, deletion acts on pending packets, and local transitions have no access to F, f or another party’s private input
--   - reading: one valid direct receipt per party and round, with malformed reports ignored → ignore ill-formed signed reports and retain the first valid channel message in delivery order; reason: the source stores a single exact receipt; arbitrary delivery order permits any valid choice by a Byzantine sender without restricting its wire behavior
--   - generalization: a computationally bounded Byzantine adversary using ideal signatures → any finite sequence of derivable Byzantine actions per round under the same ideal authentication rule, without a computation bound; reason: every source execution is admitted, and no quantitative computation or communication claim is made; the assertions concern only the resulting authenticated traces
--   - encoding: ΠOutput may return zero before the entry loop when no sender signature on one was observed → EntryAt denotes the mathematical reconstruction for the actual invocation’s snapshot even if that reconstruction need not be evaluated by the zero-return branch; reason: the entry equations denote the same local reconstruction; output retains the source’s immediate-zero test and no additional communication occurs
-- source:
--   Giovanni Deligios, Fatima Elsheimy, Simon Holmgaard Kamp, Ivana Klasovitá, Charalampos Papamanthou, Chen-Da Liu-Zhang, Julian Loss, STOC 2027 submission #196 (October 2026), Lemma 12, printed/PDF p.26; §§2–4, pp.15–31; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/196.pdf

import Definitions.hex_26.hex_8f.Def_EarlyStoppingEIG_Exact_StatementContext

namespace EarlyStoppingEIG.Exact

/-- Lemma 12, Deligios et al., STOC 2027 submission #196
(October 2026), printed/PDF p.26.
This statement concerns the concrete operational execution and local subroutines
of Sections 2–4, not a correctness certificate supplied as a hypothesis. -/
theorem lemma_12 (P : Parameters) (input : Bool) (E : Execution P)
    (run : IsExecution P input E)
    (i j : Party P) (h u : ℕ) (w : List (Party P)) (m : Message P)
    (hi : Honest P E i) (snapshot : OutputSnapshot P E i h)
    (path : IsPath P w) (faults : AllFaulty P E w) (internal : w.length < h)
    (last : w.getLast? = some j) (lower : 2 ≤ u) (upper : u ≤ w.length)
    (active : ∀ k, Honest P E k → Active P E k (u + 1))
    (member : EntryAtom.signed m ∈ EntryAt P E i h w u) :
    (∃ k a, Honest P E k ∧ SentAt P E k (u + 1) a ∧
      reported k (u + 1) a j = some (some m)) ∧
    (∀ k, Honest P E k → Seen P ((E.state (u + 1)).views k) (u + 1) m) := by sorry

end EarlyStoppingEIG.Exact
