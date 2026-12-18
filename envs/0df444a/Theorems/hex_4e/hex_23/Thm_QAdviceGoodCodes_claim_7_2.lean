-- Prove2me | Theorems.hex_4e.hex_23.Thm_QAdviceGoodCodes_claim_7_2
-- name    : QAdviceGoodCodes.claim_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:25.944355+00:00
-- url     : https://prove2.me/theorems/4e2384b8-f4a5-5b3d-8d8a-3f381f11b2df
-- title:
--   Claim 7.2 (proof of Lemma 7.1) (p. 24): without SmallSet_H, the algorithm 𝒜_1 yields a query-free sampler
-- statement:
--   In the setting of the proof of Lemma 7.1: let $\mathcal B$ make $Q\ge1$ queries with $t$-bit classical advice $z_O$ depending only on the oracle, let $\mathcal A_1(z_O)$ sample $x\leftarrow\{0,1\}^\lambda$ and run $\mathcal B^{O}(z_O,x)$, let $p>0$, and let $M_{H,S}$ and $\mathsf{SmallSet}_H$ be as defined there. For all $\ell\le2^{\lambda/2}$ there is an algorithm $\mathsf{Guesser}$ which makes no queries such that whenever $\mathsf{SmallSet}_H$ does not occur, $\mathsf{Guesser}$ outputs a list of $\ell$ distinct points of $R_{C_\lambda,H}$ with probability at least $2^{-t}\cdot\big(\frac1{256p(\lambda)^2Q(\lambda)^2}\big)^\ell$.
--
--   Differences from the source:
--   - generalization: "Whenever SmallSet_H does not occur, … there is an algorithm Guesser" (the guesser may depend on H) → ∃ Guesser ∀ H (¬SmallSet_H → bound): one guesser for all H; reason: the Guesser of the proof (Figure 2 run on 𝒜_1) does not depend on H, and Claim 7.3 averages one guesser over H
--   - reading: M_{H,S̄}: "the query mass that 𝒜_1 places on points which differ between O[H, S] and O[H, E]" (the run is not specified) → the total query mass of 𝒜_1(z_O), z_O the advice of O[H, E_λ], in its run with oracle O[H, S] on those points; 𝒜_1's mass is the average over x of ℬ(z_O, x)'s mass; reason: the Guesser simulates 𝒜_1 with the oracle 𝟙_Δ = O[H, Δ]; the hybrid step after Claim 7.3 works with either run
--   - reading: quantum query algorithm (Definition 4.1), unbounded time → published query model: unitaries U_0..U_Q interleaved with Q XOR queries, classical input (witness/advice, input string) in a basis state of the workspace, final standard-basis measurement post-processed into the output; reason: Definition 4.1 with unrestricted computation between queries; measurements deferred
--   - encoding: p(λ), Q(λ) polynomials of the proof → at the fixed λ: a real p > 0 and Q = the number of queries of ℬ, Q ≥ 1; reason: the claim is about one λ; Q ≥ 1 is needed for the random query j ← {0, …, Q − 1}
-- source:
--   arXiv:2602.09385v2, Claim 7.2 (proof of Lemma 7.1), p. 24

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Claim 7.2 (proof of Lemma 7.1)** (arXiv:2602.09385v2, p. 24). Let `ℬ` make `Q ≥ 1` queries
with `t`-bit classical advice `z_O` (a function of the oracle), let `𝒜_1(z_O)` sample
`x ← {0,1}^λ` and run `ℬ(z_O, x)`, and let `p > 0`. There is one algorithm `Guesser` which makes
no queries such that whenever `SmallSet_H` does not occur, for all `ℓ ≤ 2^{λ/2}`, `Guesser`
outputs a list of `ℓ` distinct points from `R_{C_λ,H}` with probability at least
`2^{−t} · (1/(256p(λ)²Q(λ)²))^ℓ` (one guesser for each `ℓ`, the same for every `H`). -/
theorem claim_7_2 {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (B : InputQueryAlg (Xc lam) (ZMod 2) ((Fin t → Bool) × (Fin lam → Bool)) Aux
      (Word (Fin (qOf lam)) lam (ZMod (qOf lam))))
    (z : (Xc lam → Bool) → (Fin t → Bool)) (p : ℝ) (hp : 0 < p) (hQ : 1 ≤ B.alg.T) :
    ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) → ∃ D : (Fin ℓ → Xc lam) → ℝ, IsSubDist D ∧
      ∀ H : Hash lam, ¬ SmallSet B z p B.alg.T H →
        ((2 : ℝ) ^ t)⁻¹ * (1 / (256 * p ^ 2 * (B.alg.T : ℝ) ^ 2)) ^ ℓ ≤
          guessSuccQ (qOf lam) lam D H := by sorry

end QAdviceGoodCodes
