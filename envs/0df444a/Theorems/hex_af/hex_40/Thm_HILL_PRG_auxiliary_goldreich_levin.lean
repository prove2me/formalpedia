-- Prove2me | Theorems.hex_af.hex_40.Thm_HILL_PRG_auxiliary_goldreich_levin
-- name    : HILL.PRG.auxiliary_goldreich_levin
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:14:44.283944+00:00
-- url     : https://prove2.me/theorems/af4035a5-acea-5492-b02f-2a5a8d9b6a51
-- title:
--   Goldreich–Levin hidden bit with auxiliary information
-- statement:
--   Let $S_n$ be a nonempty finite set for each $n\ge 1$, and sample $w$ uniformly from $S_n$. Write $X=x_n(w)$ for an $n$-bit secret and $V=v_n(w)$ for an $L_n$-bit observation, where $L$ is polynomially bounded. Suppose that for every uniform probabilistic polynomial-time recovery algorithm $B$, the probability
--
--   $$
--   \Pr[B(1^n,V)=X]
--   $$
--
--   is negligible. Let $Y$ be an independent uniform $n$-bit vector and $\beta$ an independent fair bit. For every polynomially bounded integer advice sequence $a$, the following distributions are computationally indistinguishable to polynomial-time distinguishers given that advice.
--
--   $$
--   (V,\langle X,Y\rangle_{\mathbb F_2},Y)\ \approx_c\ (V,\beta,Y).
--   $$
--
--   This is the qualitative auxiliary-input consequence of the Goldreich–Levin list-decoding proposition used in HILL Lemma 6.1. The secret may be statistically dependent on the observation and need not be uniquely determined by it. Recovery asks for the very secret sampled, which is important for the application to restricted pairs.
--
--   **Formalization Note** The two computational experiments use the uniform machine and random tape conventions of the mission. The recovery machine receives its observation with the unary security parameter and no advice. The conclusion concerns negligible advantage and omits the paper's quantitative time–success bounds.
-- source:
--   Håstad, Impagliazzo, Levin and Luby, A Pseudorandom Generator from Any One-Way Function, SIAM Journal on Computing 28(4) (1999), p. 1376, Proposition 4.2 and its application in Lemma 6.1, p. 1385. https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- Goldreich–Levin with an arbitrary finite auxiliary-information source.
The recovery machine must output the sampled secret exactly. -/
theorem auxiliary_goldreich_levin
    {Ω : ℕ → Type} [∀ n, DecidableEq (Ω n)]
    (S : ∀ n, Finset (Ω n)) (x v : ∀ n, Ω n → Bits)
    (L : ℕ → ℕ) (hL : IsPoly L)
    (hS : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hmem : ∀ n, 1 ≤ n → ∀ w ∈ S n, x n w ∈ cube n ∧ v n w ∈ cube (L n))
    (hard : ∀ B : Adv, Negligible (fun n =>
      uniformProb (S n ×ˢ cube (B.coins n))
        (fun z => B.run (enc n (v n z.1 ++ z.2)) = x n z.1)))
    (a : ℕ → ℕ) (ha : IsPoly a) :
    CompIndist a (fun n => L n + 1 + n)
      (fun n => lawOn (S n ×ˢ cube n)
        (fun z => v n z.1 ++ ip (x n z.1) z.2 :: z.2))
      (fun n => lawOn ((S n ×ˢ cube n) ×ˢ (Finset.univ : Finset Bool))
        (fun z => v n z.1.1 ++ z.2 :: z.1.2)) := by sorry

end HILL.PRG
