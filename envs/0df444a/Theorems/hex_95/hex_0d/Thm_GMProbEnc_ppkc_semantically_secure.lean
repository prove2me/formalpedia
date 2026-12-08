-- Prove2me | Theorems.hex_95.hex_0d.Thm_GMProbEnc_ppkc_semantically_secure
-- name    : GMProbEnc.ppkc_semantically_secure
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:46.512491+00:00
-- url     : https://prove2.me/theorems/950d236e-ed8a-5311-837f-db6e0d09e172
-- title:
--   Probabilistic PKCs are semantically secure (Section 5.2, unlabelled)
-- statement:
--   **Probabilistic PKCs are semantically secure** (Section 5.2, p. 286, unlabelled: "We prove that every polynomially secure public key cryptosystem is semantically secure. Thus probabilistic PKCs are semantically secure."). Let $\mathbf B$ be an unapproximable trapdoor predicate with secret function $\sigma$, and let $\Pi$ be a server that, for every message generator $MG$, is a public key cryptosystem for $MG$ and a probabilistic public key cryptosystem with UTP $\mathbf B$. Then $\Pi$ is semantically secure on the parameters $k\in N'$: for every $MG$, every family $f_{MG}$ of arbitrary functions and all polynomials $P,Q$, the size of a smallest circuit that $(P,Q,k)$-computes $f_{MG}$ from $\Pi$ grows faster than any polynomial in $k$.
--
--   Differences from the source:
--   - reading: 'probabilistic polynomial time' for the exact samplers (trapdoor (2a), constructibility (2c)), the server Π and the encryption algorithms → Las Vegas expected polynomial time (LVAlg.IsExpPoly): a probabilistic polynomial-time trial (published CoinAlg.IsPPT) repeated with fresh coins until it succeeds, succeeding with probability ≥ 1/q(|input|); this is the restart form of expected polynomial time; reason: exact uniform sampling on a set whose size is not a power of 2 is impossible for a fair-coin machine with a worst-case time bound; the paper's own samplers are rejection loops (p. 279 'Else go to Step 1', p. 296 'terminates in expected time which is polynomial in k'); every probabilistic polynomial-time algorithm is such an algorithm
--   - encoding: Π outputs the descriptions of algorithms E and D; the adversary's circuits receive the description of E → gen outputs a pair of strings (e, d); fixed machines enc and dec run the algorithm described by e (resp. d); circuits receive e; reason: a universal machine runs a described algorithm with its polynomial clock; for a PPKC the description of E is the index i (p. 284, 'upon receiving as input i')
--   - generalization: Π is one machine taking the description of MG as input → Π is any family Pk : MsgGen → PKC, Pk MG being Π on inputs (k, MG); reason: every machine Π gives such a family; the statement holds for every family, so it specializes to the paper's
--   - reading: PKC condition (1): on inputs of size n, E and D halt within n^c steps → enc runs in (expected) polynomial time and dec in polynomial time in the length of their whole input (the description and the message, resp. ciphertext); reason: read literally, E would run in constant time on 1-bit messages, which no PPKC achieves; Section 4.3 says encryption takes 'probabilistic time polynomial in k and l' (p. 280)
--   - encoding: probabilistic polynomial-time Turing machines (message generators) → the published CoinAlg with IsPPT (one polynomial-time multi-stack Turing machine maps the input and a polynomial number of coins to the output); reason: any polynomial-time machine reads at most polynomially many coins
--   - encoding: 'Without loss of generality, all m ∈ M_k have the same length l_k = Q(k)' (p. 282) → MsgGen carries the polynomial len and IsMG requires every message of M_k to have length len(k); reason: the paper's standing assumption on message generators, needed for the message-finder's 2l_k outputs
--   - reading: S_k a set of k-bit integers; σ : ⋃S_k → ℕ with |σ(x)| < Q(|x|) → S_k a set of k-bit strings (leading zeros allowed); σ(i) a bit string of length < Q(|i|); reason: an index n#y of Q* is a concatenation of binary strings (p. 278), so indices are strings; a natural number and its binary string carry the same information
--   - reading: 'for a fraction 1/P(k)' of the elements of a set → at least a fraction: #{good} ≥ (1/P(k))·#set (#set ≤ P(k)·#good in ℕ for subsets); reason: the exact-fraction reading is equivalent for these lower bounds (a larger set only makes the circuit's task harder) and avoids non-integral cardinalities
--   - encoding: a PPKC is defined for k ∈ N' (the UTP's index set) → IsPKCFor and the security notions take the index set N' = F.idx; reason: the asymptotics run over the k for which the system is defined (Theorem 5.1's proof: 'k ∈ N'')
--   - reading: the decryption algorithm D is specified by σ(i) and calls the trapdoor machine on inputs i, σ(i), x_j (p. 281) → Π outputs (e, d) = (i, σ(i)) and dec reads only d and the ciphertext; reason: a PPKC whose D needs i is covered by taking the secret σ'(i) = (i, σ(i)), which satisfies clauses (2b) and (2c) whenever σ does (σ is universally quantified)
--   - encoding: p_E = max_{v ∈ V} Σ_{m ∈ f_E^{-1}(v)} p_m and Prob(y = f_E(m)) > p_E + 1/Q(k) → Prob(y = f_E(m)) > Pr[f_E(m) = v] + 1/Q(k) for every string v; reason: M_k is finite, so the maximum is attained and the two conditions coincide
--   - encoding: f_E : M_k → V for an arbitrary set V; the circuit outputs a string y → f : ℕ → List Bool → List Bool → List Bool (f k e = f_E), values in strings, compared with the circuit's output string; reason: y = f_E(m) compares a string with an element of V, so V is a set of strings
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: c_k (a minimum circuit size) grows faster than any polynomial in k → for every polynomial R, for all sufficiently large k (in N'), every circuit with the property has more than R(k) gates; reason: the paper's own phrasing of the QRA (p. 292); a minimum over an empty set of circuits is +∞, never 0
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 5.2, p. 286 (unlabelled)

import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Probabilistic PKCs are semantically secure** (Goldwasser and Micali, J. Comput. Syst. Sci. 28
(1984), Section 5.2, p. 286, unlabelled; Theorem 5.1 followed by Theorem 5.2). For every
unapproximable trapdoor predicate `B` with secret `σ` and every server `Π` that, for every message
generator `MG`, is a public key cryptosystem for `MG` and a probabilistic public key cryptosystem with
UTP `B`, `Π` is semantically secure on the parameters `k ∈ N'`. -/
theorem ppkc_semantically_secure (F : PredFamily) (σ : List Bool → List Bool)
    (hF : F.IsUTPWith σ) (Pk : MsgGen → PKC)
    (hPk : ∀ MG : MsgGen, MG.IsMG → (Pk MG).IsPKCFor F.idx MG ∧ (Pk MG).IsPPKC F σ) :
    SemSecure F.idx Pk := by sorry

end GMProbEnc
