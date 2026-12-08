-- Prove2me | Theorems.hex_88.hex_0f.Thm_PauliPureTomo_proposition_17
-- name    : PauliPureTomo.proposition_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:08.65317+00:00
-- url     : https://prove2.me/theorems/880f11ba-19c9-5523-aa02-ec3749448979
-- title:
--   Proposition 17 — an $O(d)$-space sampler for $\pm1$ variables with mean $\langle\psi|P|\psi\rangle$
-- statement:
--   Let $|\psi\rangle$ be an $n$-qubit pure state and $d=2^n$. There is a data structure with setup and query algorithms (the same programs for every $n$) such that: given the list of the $2^n$ amplitudes of $|\psi\rangle$, the setup runs in time $\tilde O(d)$, i.e. at most $C\,2^n(n+1)^k$; every query with a Pauli string $P\in\{I,X,Y,Z\}^{\otimes n}$ runs in time $O(\log d)$, i.e. at most $C(n+1)$, and returns a Rademacher variable with expectation $\langle\psi|P|\psi\rangle$ (its value is $\pm1$ on every tape and it equals $+1$ with probability $\tfrac12(1+\langle\psi|P|\psi\rangle)$); setup and queries together write at most $C\,2^n$ memory cells. Repeated queries are independent.
--
--   Differences from the source:
--   - encoding: time and space with no cost model fixed → executed instructions and written cells of the published randomized real RAM `MatMulTimeLP`, worst case over the tape; reason: the paper fixes no model; this unit-cost real RAM with a uniform draw per step is the standard one for these bounds (declared in the module `basisSchemeSuccess`/`runFrom`)
--   - reading: time $O(\log d)$, setup $\tilde O(d)$, space $O(d)$ → $\le C(n+1)$, $\le C2^n(n+1)^k$, $\le C2^n$ cells with absolute $C,k$; reason: $\log d=n$; $n+1$ also covers $n=0$, where $\log d=0$ and no step count can be $0$
--   - encoding: a data structure answering queries with independent samples → a static structure: each query runs from the post-setup memory with the query in cells $0..n-1$ and a fresh tape; output in cell $n$; reason: independence of repeated queries holds by construction
--   - encoding: “outputs a Rademacher variable with expectation $\langle\psi|P|\psi\rangle$” → the answer is $\pm1$ on every tape, measurable in the tape, and $\Pr[+1]=\tfrac12(1+\langle\psi|P|\psi\rangle)$; reason: the law of a $\pm1$ variable is fixed by its mean
--   - encoding: “a pure quantum state”, query “a Pauli matrix $P$” → a unit vector; $P\in\{I,X,Y,Z\}^n$ (letters); reason: the proof’s global phase $\omega$ only factors $Y=iXZ$; the Hermitian Pauli strings are the queries
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Proposition 17, p. 15 (proof pp. 16–17)

import Mathlib
import Definitions.hex_7c.hex_b5.Def_PauliPureTomo_runFrom

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing MatMulTimeLP

/-- Proposition 17, arXiv:2601.04444v2, p. 15 (alias-method sampler), on the randomized real RAM:
from the list of `2^n` amplitudes of a pure state `ψ`, a setup of time `Õ(d)` builds a static
structure; every query `P ∈ {I,X,Y,Z}^{⊗n}` runs in time `O(log d)` (`≤ C(n+1)`) and returns a
`±1` variable with mean `⟨ψ|P|ψ⟩`; setup and queries write at most `O(d)` cells. -/
theorem proposition_17 :
    ∃ (S Qp : Program) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (n : ℕ) (ψ : Vec n), IsUnitVec ψ →
        ∃ (TS TQ : ℕ) (cells : Finset (Bool × ℕ)),
          (TS : ℝ) ≤ C * 2 ^ n * ((n : ℝ) + 1) ^ k ∧
          (TQ : ℝ) ≤ C * ((n : ℝ) + 1) ∧
          (cells.card : ℝ) ≤ C * 2 ^ n ∧
          RunsWithin S ((n : ℝ) :: ampList ψ) TS ∧
          (∀ ω₀ : Tape, ∀ t < TS, ∀ c,
            writeTarget S (stateAt S ((n : ℝ) :: ampList ψ) ω₀ t) = some c → c ∈ cells) ∧
          ∀ (ω₀ : Tape) (P : Pauli n),
            (∀ ω : Tape, ∃ t ≤ TQ,
              IsHalted Qp (runFrom Qp ω (queryInit (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P) t)) ∧
            (∀ ω : Tape, ∀ t < TQ, ∀ c,
              writeTarget Qp (runFrom Qp ω
                (queryInit (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P) t) = some c → c ∈ cells) ∧
            (∀ ω : Tape,
              queryAnswer Qp (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P TQ ω = 1 ∨
              queryAnswer Qp (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P TQ ω = -1) ∧
            Measurable (queryAnswer Qp (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P TQ) ∧
            tapeLaw {ω | queryAnswer Qp (stateAt S ((n : ℝ) :: ampList ψ) ω₀ TS) P TQ ω = 1} =
              ENNReal.ofReal ((1 + pureExpect ψ P) / 2) := by sorry

end PauliPureTomo
