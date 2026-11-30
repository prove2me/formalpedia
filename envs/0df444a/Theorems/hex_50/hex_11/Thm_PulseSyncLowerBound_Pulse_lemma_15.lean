-- Prove2me | Theorems.hex_50.hex_11.Thm_PulseSyncLowerBound_Pulse_lemma_15
-- name    : PulseSyncLowerBound.Pulse.lemma_15
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-11-08T11:02:09.363252+00:00
-- url     : https://prove2.me/theorems/501165b6-9eb2-435b-bbc2-81dcb2d560f1
-- title:
--   Lemma 15 — integer output potential
-- statement:
--   Let $\sigma,f,n,q\in\mathbb N$ satisfy $q>\max\{2\sigma,1\}$, $f>0$, and $n>f+2$. Let $\mathcal A$ be a deterministic protocol with arbitrary finite nonempty local state spaces in the synchronous crash model. Assume that every execution with at most $f$ total crashes has a $\sigma$-lift from $T=\lfloor f/2\rfloor$. Set $X=R(T,2)$ and $Y=R(T+1,1)$ using all full initial configurations.
--
--   There exists one map $\ell:V(X)\to\mathbb Z$ satisfying both
--
--   $$\ell(v)-\ell(u)=D(u,v)\quad(\{u,v\}\in E(X)),$$
--   $$\operatorname{out}(u)=\ell(u)\bmod q\quad(u\in V(X)).$$
--
--   Thus the potential simultaneously represents the signed offsets and lifts every vertex output. Neither clause is omitted or assumed as protocol data.
--
--   Differences from the source:
--   - encoding: processes numbered 1 through n with pairwise disjoint finite local state sets (operationally nonempty) → Fin n identities and arbitrary finite nonempty dependent local state types, with identity-tagged states and views; reason: zero-based relabelling and tagged disjoint union preserve every process, state, and execution; nonemptiness is the operational state convention used explicitly in the Lemma 12 proof
--   - encoding: outputs in Zq and lifts on non-faulty processes times Z → Fin q outputs and integer lifts on all identities at natural times, constrained only on non-faulty identities and t at least T; reason: Fin q is exactly the residue-label set; unconstrained identities and negative times extend arbitrarily, so all L1--L3 instances are preserved
--   - encoding: maps on the actual vertex set V(X) → maps on ambient tagged views constrained only when their singleton or edge is a face; reason: any map on actual vertices extends arbitrarily to the unused ambient views; no unreachable view is made a vertex
--   - generalization: the Section 6 protocol solves non-trivial counting, including N1 and N2 → assume only the universal lift property N1; reason: these statements concern local consistency, not indefinite progress; every source protocol satisfies N1, and the source proofs of Lemmas 13--17 do not use N2
-- source:
--   Joel Rybicki, STOC 2027 submission #508 (October 2026), pinned published-basis artifact; Lemma 15; PDF p.22 / printed p.20; papers/stoc2027-508/source.pdf; SHA-256 5237f877941c17d0913977954f4f4b6ccba70f65ceae5dc47f15029dbd68765f.

import Definitions.hex_a6.hex_9a.Def_PulseSyncLowerBound_Pulse_Offsets

namespace PulseSyncLowerBound.Pulse

attribute [local instance] Classical.propDecidable Classical.decEq

theorem lemma_15 {n q f σ : ℕ} (P : Protocol n (Fin q))
    (hq : max (2 * σ) 1 < q) (hf : 0 < f) (hn : f + 2 < n)
    (hN1 : LiftResilient P f σ (f / 2)) :
    ∃ ℓ : TaggedView P (f / 2) → ℤ, OutputPotential P f σ ℓ := by sorry

end PulseSyncLowerBound.Pulse
