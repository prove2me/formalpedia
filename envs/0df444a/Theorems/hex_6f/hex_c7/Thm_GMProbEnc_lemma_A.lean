-- Prove2me | Theorems.hex_6f.hex_c7.Thm_GMProbEnc_lemma_A
-- name    : GMProbEnc.lemma_A
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:04.956788+00:00
-- url     : https://prove2.me/theorems/6fc75349-9ce2-50bc-9497-23f5b8ed574e
-- title:
--   Lemma A (proof of Theorem 5.2) — finding a value whose output frequency changes (corrected: input E, not i ∈ S_k)
-- statement:
--   **Lemma A** (proof of Theorem 5.2, p. 288). Let the encryption algorithms of $\Pi$ run in expected polynomial time, let $Q$ be a polynomial and $\varepsilon_k=1/Q(k)$. For every constant $c>0$ there is a probabilistic polynomial-time algorithm that, on input $1^k$, a circuit $C$ (the paper's $C_k$), the description $e$ of an encryption algorithm $E$, the fixed message $\mu$ and a message $\xi\in\bar M$ — that is, $|r^E_{\xi,v}-r^E_{\mu,v}|>\varepsilon_k^2/10$ for some $v$, where $r^E_{m,v}$ is the probability that $C$ outputs $v$ on inputs $E$ and $\alpha\in E(m)$ — finds a $v$ with
--   $$|r^E_{\xi,v}-r^E_{\mu,v}|>\varepsilon_k^2/20$$
--   with probability at least $1-1/k^c$ (for $k\ge1$).
--
--   Differences from the source:
--   - correction: 'on input i ∈ S_k and ξ ∈ M̄' → on input the encryption algorithm E (its description e) and ξ ∈ M̄; reason: typo: S_k is the set of encryption algorithms E of the proof (p. 288, '(2) the subset S_k ⊆ Π(k, MG)', 'k will belong to N' and i to S_k' with E ∈ S_k in (3)); the lemma's algorithm samples encryptions 'using encryption algorithm E'
--   - generalization: E ∈ S_k, the circuit C_k with < P₂(k) gates fixed in the proof, μ fixed → every description e, every circuit C and every μ, given to one algorithm as inputs; its running time is polynomial in the input length (poly(k) in the proof's context); reason: the paper's algorithm works for any E, C_k and μ; a single algorithm taking them as inputs specializes to each fixed choice
--   - generalization: Π a public key cryptosystem → only the encryption algorithm of Π is assumed to run in expected polynomial time; reason: the proof samples only encryptions
--   - reading: 'with probability 1 − (1/k^c)' → with probability at least 1 − 1/k^c; reason: a success probability bound
--   - encoding: probability 1 − 1/k^c for every k → k ≥ 1; reason: 1/k^c is undefined at k = 0 (Lean's 1/0^c = 0 would demand probability 1)
--   - reading: 'probabilistic poly(k) time algorithm' → a published CoinAlg with IsPPT (worst-case polynomial time in the input length); reason: the paper's sampling algorithm stops after a fixed sample size; expected-time encryption is simulated with a polynomial number of retries at negligible extra error
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: Π outputs the descriptions of algorithms E and D; the adversary's circuits receive the description of E → gen outputs a pair of strings (e, d); fixed machines enc and dec run the algorithm described by e (resp. d); circuits receive e; reason: a universal machine runs a described algorithm with its polynomial clock; for a PPKC the description of E is the index i (p. 284, 'upon receiving as input i')
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Lemma A (proof of Theorem 5.2), p. 288

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Lemma A** (proof of Theorem 5.2) (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984),
p. 288). Let the encryption algorithms of `Π` run in expected polynomial time and let `ε_k = 1/Q(k)`.
For every constant `c > 0` there is a probabilistic polynomial-time algorithm (the published
`CoinAlg.IsPPT`) that on input `1^k`, a circuit `C` (the paper's `C_k`), the description `e` of an
encryption algorithm `E`, the fixed message `μ` and a message `ξ ∈ M̄` (some `v` has
`|r^E_{ξ,v} − r^E_{μ,v}| > ε_k²/10`, where `r^E_{m,v}` is the probability that `C` outputs `v` on
inputs `E` and `α ∈ E(m)`) finds a `v` with `|r^E_{ξ,v} − r^E_{μ,v}| > ε_k²/20` with probability at
least `1 − 1/k^c` (`k ≥ 1`). -/
theorem lemma_A (Pk : PKC) (hE : Pk.enc.IsExpPoly) (Q : ℕ[X]) (hQ : PosPoly Q) (c : ℝ)
    (hc : 0 < c) :
    ∃ A : CoinAlg (fun a : ℕ × AnyCircuit × List Bool × List Bool × List Bool =>
        unary a.1 ++ encStr a.2.1.2.2.code ++ encStr a.2.2.1 ++ encStr a.2.2.2.1 ++
          encStr a.2.2.2.2),
      A.IsPPT ∧
        ∀ (k : ℕ), 1 ≤ k → ∀ (C : AnyCircuit) (e μ ξ : List Bool),
          let r := fun (m v : List Bool) => prob (Pk.encLaw e m) fun α => C.2.2.evalStr (advInput e α) = v
          (∃ v : List Bool, |r ξ v - r μ v| > recip Q k ^ 2 / 10) →
            prob (coinAlgLaw A (k, C, e, μ, ξ)) (fun v => |r ξ v - r μ v| > recip Q k ^ 2 / 20) ≥
              1 - 1 / (k : ℝ) ^ c := by sorry

end GMProbEnc
