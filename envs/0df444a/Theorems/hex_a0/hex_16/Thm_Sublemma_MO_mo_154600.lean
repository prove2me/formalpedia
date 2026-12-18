-- Prove2me | Theorems.hex_a0.hex_16.Thm_Sublemma_MO_mo_154600
-- name    : Sublemma.MO.mo_154600
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:29.314724+00:00
-- url     : https://prove2.me/theorems/a016f012-7363-5228-8f99-bf6e8ea4e722
-- title:
--   Separating infinite words sharing factors by automata
-- statement:
--   # Separating infinite words sharing factors by automata
--
--   Source: https://mathoverflow.net/questions/154600
--   Credit: @joaonevess
--
--   The question (quoted): "Two infinite words $\xi, \eta \in X^{\omega}$ are separated by an
--   (Büchi-)automaton if it accepts one but not the other. Denote by $F_n(\xi)$ the factors of length
--   $n$ of an infinite word $\xi$ and also by $F_n^{\infty}(\xi)$ the factors of length $n$ that occur
--   infinitely often. Define [...] $\xi \sim_k^{\infty} \eta$ iff $\xi[1\ldots k] = \eta[1\ldots k]
--   \land F_k^{\infty}(\xi) = F_k^{\infty}(\eta)$. [...] Are there any lower bounds on the size of an
--   automata separating two words with $\xi \sim_k^{\infty} \eta$?" A Büchi automaton accepts a word
--   when some run visits a state of the prescribed accepting set infinitely often.
--
--   The top answer (score 1) settles it in the negative: "The second relation does not help either
--   with lower bounds on separating automata": for every `i` it gives two words with
--   $\xi_i \sim_i^{\infty} \eta_i$ that a 3-state automaton separates. (The disproof uses the simpler
--   pair `0^k 1 0^ω`, `0^(k+1) 1 0^ω`, also separated by a 3-state automaton that tests the parity of
--   the position of the letter `1`.)
--
--   How the notions are read:
--   * A lower bound is meaningful only if it grows with `k`, so the claim is read as: the number of
--     states needed to separate two distinct words with $\xi \sim_k^{\infty} \eta$ tends to infinity
--     with `k`, that is, for every `c` there is a `k` such that every Büchi automaton separating two
--     distinct `∼_k^∞`-equivalent words has more than `c` states. (The relations get finer as `k`
--     grows, so "for some `k`" and "for all large `k`" agree here.)
--   * `X` is any finite alphabet. Infinite words are maps `ℕ → X`, indexed from `0`, so the prefix
--     $\xi[1\ldots k]$ is the first `k` letters.
--   * A factor of length `k` occurring at position `p` is `fun j : Fin k ↦ ξ (p + j)`; it occurs
--     infinitely often when it occurs at arbitrarily large positions.
--   * A (nondeterministic) Büchi automaton with `s` states has states `Fin s`, a set of initial
--     states, a transition relation and a set of accepting states; its size is `s`. A run on `ξ`
--     starts in an initial state and follows the transitions; the automaton accepts `ξ` when some run
--     is in an accepting state at arbitrarily large times.
--
--   Left out: question 1 (about `∼_k`, which the asker already answers himself with an example) and the
--   asker's guess about his own example; they are not claims about the question asked.
-- source:
--   https://mathoverflow.net/questions/154600

import Mathlib
import Definitions.hex_e0.hex_0c.Def_Sublemma_Rem_mo_154600

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_154600 :
    ∀ (X : Type) [Fintype X], ∀ c : ℕ, ∃ k : ℕ, ∀ ξ η : ℕ → X, ξ ≠ η → SimInf k ξ η →
      ∀ (s : ℕ) (A : BuchiAutomaton X s), Separates A ξ η → c < s := by sorry
end Sublemma.MO
