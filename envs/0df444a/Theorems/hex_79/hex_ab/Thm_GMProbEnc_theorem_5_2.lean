-- Prove2me | Theorems.hex_79.hex_ab.Thm_GMProbEnc_theorem_5_2
-- name    : GMProbEnc.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:19.914512+00:00
-- url     : https://prove2.me/theorems/79abc9b6-d5e9-5cae-8d92-20e5f82b38b7
-- title:
--   Theorem 5.2 — each polynomially secure public key cryptosystem is semantically secure
-- statement:
--   **Theorem 5.2** (p. 287). Each polynomially secure public key cryptosystem is semantically secure.
--
--   Precisely: let $\Pi$ be a server that, for every message generator $MG$, is a public key cryptosystem for $MG$ on the parameters $k\in N'$. If $\Pi$ is polynomially secure on $N'$, then $\Pi$ is semantically secure on $N'$: for every message generator $MG$, every family $f_{MG}=\{f_E\}$ of arbitrary (not necessarily computable) functions with string values and all polynomials $P,Q$, for every polynomial $R$, for all sufficiently large $k\in N'$, every circuit that $(P,Q,k)$-computes $f_{MG}$ from $\Pi$ has more than $R(k)$ gates. The paper's case is $N'=\mathbb N$.
--
--   Differences from the source:
--   - generalization: parameters k ∈ ℕ → any index set N' of parameters, for both notions; reason: the proof works for each k separately; N' = ℕ is the paper's case
--   - generalization: Π is one machine taking the description of MG as input → Π is any family Pk : MsgGen → PKC, Pk MG being Π on inputs (k, MG); reason: every machine Π gives such a family; the statement holds for every family, so it specializes to the paper's
--   - encoding: Π outputs the descriptions of algorithms E and D; the adversary's circuits receive the description of E → gen outputs a pair of strings (e, d); fixed machines enc and dec run the algorithm described by e (resp. d); circuits receive e; reason: a universal machine runs a described algorithm with its polynomial clock; for a PPKC the description of E is the index i (p. 284, 'upon receiving as input i')
--   - reading: 'probabilistic polynomial time' for the exact samplers (trapdoor (2a), constructibility (2c)), the server Π and the encryption algorithms → Las Vegas expected polynomial time (LVAlg.IsExpPoly): a probabilistic polynomial-time trial (published CoinAlg.IsPPT) repeated with fresh coins until it succeeds, succeeding with probability ≥ 1/q(|input|); this is the restart form of expected polynomial time; reason: exact uniform sampling on a set whose size is not a power of 2 is impossible for a fair-coin machine with a worst-case time bound; the paper's own samplers are rejection loops (p. 279 'Else go to Step 1', p. 296 'terminates in expected time which is polynomial in k'); every probabilistic polynomial-time algorithm is such an algorithm
--   - reading: PKC condition (1): on inputs of size n, E and D halt within n^c steps → enc runs in (expected) polynomial time and dec in polynomial time in the length of their whole input (the description and the message, resp. ciphertext); reason: read literally, E would run in constant time on 1-bit messages, which no PPKC achieves; Section 4.3 says encryption takes 'probabilistic time polynomial in k and l' (p. 280)
--   - encoding: probabilistic polynomial-time Turing machines (message generators) → the published CoinAlg with IsPPT (one polynomial-time multi-stack Turing machine maps the input and a polynomial number of coins to the output); reason: any polynomial-time machine reads at most polynomially many coins
--   - encoding: 'Without loss of generality, all m ∈ M_k have the same length l_k = Q(k)' (p. 282) → MsgGen carries the polynomial len and IsMG requires every message of M_k to have length len(k); reason: the paper's standing assumption on message generators, needed for the message-finder's 2l_k outputs
--   - encoding: p_E = max_{v ∈ V} Σ_{m ∈ f_E^{-1}(v)} p_m and Prob(y = f_E(m)) > p_E + 1/Q(k) → Prob(y = f_E(m)) > Pr[f_E(m) = v] + 1/Q(k) for every string v; reason: M_k is finite, so the maximum is attained and the two conditions coincide
--   - encoding: f_E : M_k → V for an arbitrary set V; the circuit outputs a string y → f : ℕ → List Bool → List Bool → List Bool (f k e = f_E), values in strings, compared with the circuit's output string; reason: y = f_E(m) compares a string with an element of V, so V is a set of strings
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: c_k (a minimum circuit size) grows faster than any polynomial in k → for every polynomial R, for all sufficiently large k (in N'), every circuit with the property has more than R(k) gates; reason: the paper's own phrasing of the QRA (p. 292); a minimum over an empty set of circuits is +∞, never 0
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Theorem 5.2, p. 287

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Theorem 5.2** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 287). Each
polynomially secure public key cryptosystem is semantically secure: if a server `Π` is, for every
message generator `MG`, a public key cryptosystem for `MG` on the parameters `k ∈ N'`, and `Π` is
polynomially secure on `N'`, then `Π` is semantically secure on `N'` (for every `MG`, every family of
arbitrary functions `f_E` and all polynomials `P, Q`). The paper's case is `N' = ℕ`. -/
theorem theorem_5_2 (N' : Set ℕ) (Pk : MsgGen → PKC)
    (hPk : ∀ MG : MsgGen, MG.IsMG → (Pk MG).IsPKCFor N' MG) (hsec : PolySecure N' Pk) :
    SemSecure N' Pk := by sorry

end GMProbEnc
