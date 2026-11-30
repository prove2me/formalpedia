-- Prove2me | Theorems.hex_d4.hex_72.Thm_ForgetAlt_lemma_3_7_math
-- name    : ForgetAlt.lemma_3_7_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:23.8979+00:00
-- url     : https://prove2.me/theorems/d4725afb-a409-58e9-87ba-17207cb51ced
-- title:
--   Lemma 3.7 (R1)–(R4) without the running time
-- statement:
--   Let $(G,M)$ be a matching system on a finite vertex set, extended by the super free vertex $f$ and the vertices $a_u$. Let $T$ be any alternating base tree and fix minimum incoming edges $e^*_T(x)$ arbitrarily. Then one can choose, for every vertex $x$ and parity $\theta$ with $\mathrm{dist}^\theta(x)<\infty$, a shortest $\theta$-alternating path $P_T(x,\theta)$ from $f$ to $x$ such that:
--
--   1. (R1) if $\theta=\alpha(x)$, every non-tree edge $e'$ of $P_T(x,\theta)$ has $\mathrm{vlevel}(e')<2\,\mathrm{dist}^\alpha(x)$;
--   2. (R2) if $\theta=\beta(x)$, every non-tree edge $e'$ of $P_T(x,\theta)$ has $\mathrm{level}(e')\le \mathrm{level}(e^*_T(x))$;
--   3. (R3) for every finite-volume non-tree edge $e$ at $x$ with $\theta=\rho(e)$, $\mathrm{level}_T(P_T(x,\theta))<\mathrm{level}(e)$, and if moreover $e\notin E^+_H(x)$ then $\mathrm{vlevel}_T(P_T(x,\theta))<\mathrm{vlevel}(e)$;
--   4. (R4, correctness part) for every vertex $s$ of $P_T(x,\theta)$ such that the suffix $P_T(x,\theta)[s,x]$ lies in $T(s)$, the call $\mathrm{PathConstruction}(T,s,x,\theta,e^*_T(x))$ returns this suffix.
--
--   This is the mathematical content of the milestone Lemma 3.7, without the word-RAM running-time clause of (R4).
--
--   **Formalization Note** The vertex type is any finite type with decidable equality (needed for `Walk.dropUntil`); "returns" is `PCReturns` (the fuelled procedure returns the list for all large enough fuel).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Lemma 3.7, printed pp.20–21 (PDF pp.21–22)

import Mathlib
import Definitions.hex_18.hex_98.Def_ForgetAlt_PathConstruction

namespace ForgetAlt

open BergeMatching.Core

theorem lemma_3_7_math {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (par : ExtV V → ExtV V) (hT : IsABT G M par)
    (mie : ExtV V → Sym2 (ExtV V)) (hmie : MIEChoice G M par mie) :
    ∃ PT : ∀ (x : ExtV V) (θ : Parity), dist G M θ x < ⊤ → (extGraph G M).Walk .f x,
      ∀ (x : ExtV V) (θ : Parity) (h : dist G M θ x < ⊤),
        (IsAltPath (extMatching G M) (PT x θ h) ∧ parityOf (PT x θ h).length = θ ∧
          ((PT x θ h).length : ℕ∞) = dist G M θ x) ∧
        (θ = alpha G M x → ∀ e' ∈ (PT x θ h).edges, ¬ IsTreeEdge G M par e' →
          vlevelE G M e' < 2 * distA G M x) ∧
        (θ = beta G M x → ∀ e' ∈ (PT x θ h).edges, ¬ IsTreeEdge G M par e' →
          level G M e' ≤ level G M (mie x)) ∧
        (∀ e ∈ (extGraph G M).edgeSet, x ∈ e → ¬ IsTreeEdge G M par e → vlevelE G M e < ⊤ →
          θ = rho G M e →
            levelT G M par (PT x θ h) < level G M e ∧
            (e ∉ EplusH G M x → vlevelT G M par (PT x θ h) < vlevelE G M e)) ∧
        (∀ (s : ExtV V) (hs : s ∈ (PT x θ h).support),
          (∀ w ∈ ((PT x θ h).dropUntil s hs).support, InSubtree G M par s w) →
            PCReturns G M par mie s x θ (mie x) ((PT x θ h).dropUntil s hs).support) := by sorry

end ForgetAlt
