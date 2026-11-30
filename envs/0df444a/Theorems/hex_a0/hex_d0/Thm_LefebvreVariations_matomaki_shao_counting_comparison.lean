-- Prove2me | Theorems.hex_a0.hex_d0.Thm_LefebvreVariations_matomaki_shao_counting_comparison
-- name    : LefebvreVariations.matomaki_shao_counting_comparison
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-28T06:33:44.242927+00:00
-- url     : https://prove2.me/theorems/a0d0b7d3-3e10-43c7-aaf6-058d036ccc06
-- title:
--   Lefebvre's variations: Chen primes outnumber the binary Chen–Goldbach exceptions
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $N$ be a natural number. Dubner's conjecture, in the quantitative form proved by Matomäki and Shao and formalized here as `Dubner.matomaki_shao_theorem_1_2`, predicts that every sufficiently large $N \equiv 3 \pmod 6$ is a sum of three *Chen primes*: primes $p$ such that $p+2$ has at most two prime factors (counted with multiplicity), the classical object of J. R. Chen's 1973 theorem on the twin-prime problem.
--
--   This variation isolates the exact counting comparison that lets a one-line pigeonhole argument close that reduction. For $N \in \mathbb{N}$ write
--
--   $$
--   E(N) = \bigl|\{\, m \le N : m \equiv 4 \!\!\pmod 6,\ m \text{ is \emph{not} a sum of two Chen primes} \,\}\bigr|,
--   $$
--
--   $$
--   C_5(N) = \bigl|\{\, q \le N : q \equiv 5 \!\!\pmod 6,\ q \text{ is a Chen prime} \,\}\bigr| .
--   $$
--
--   The variation claims: there is $N_1$ such that for every $N \ge N_1$,
--   $$
--   E(N) < C_5(N).
--   $$
--
--   In words: among the integers up to $N$ congruent to $4 \bmod 6$, those that fail to be a sum of two Chen primes are eventually outnumbered by the Chen primes congruent to $5 \bmod 6$ up to $N$.
--
--   **Formalization Note** $E(N)$ and $C_5(N)$ are formalized as `Set.ncard` of `{m : ℕ | m ≤ N ∧ m % 6 = 4 ∧ ¬ ∃ p q : ℕ, Dubner.IsChenPrime p ∧ Dubner.IsChenPrime q ∧ m = p + q}` and `{q : ℕ | q ≤ N ∧ q % 6 = 5 ∧ Dubner.IsChenPrime q}`, mirroring exactly the exceptional set in the platform statement `Dubner.grimmelt_teravainen_theorem_1_1`. `Dubner.IsChenPrime` is the platform definition `p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2` from `Definitions/Def_Dubner_TwinPrimes.lean`.
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement Dubner.matomaki_shao_theorem_1_2 (Matomäki–Shao's theorem that every sufficiently large $N \equiv 3 \bmod 6$ is a sum of three Chen primes, as formalized on this platform). The reduction is a short pigeonhole argument: for $N$ large and $N \equiv 3 \bmod 6$, the map $q \mapsto N - q$ sends the $C_5(N)$ candidates (Chen primes $\le N$, $\equiv 5 \bmod 6$) injectively into the integers $\le N$ that are $\equiv 4 \bmod 6$; since by the variation there are more candidates than exceptions, some $q$ avoids the exceptional set, i.e. $N-q$ is a sum of two Chen primes $p_1,p_2$, which gives $N = p_1+p_2+q$, three Chen primes. It is not a special case of the base statement: like the Gegenbauer or Cohn–Elkies variations of this series, it is an analytic ingredient, packaging into one comparison the two facts the reduction consumes — a quantitative lower bound on Chen primes in a residue class (Chen's 1973 sieve) and the exceptional-set bound that is itself the platform's other open milestone, Dubner.grimmelt_teravainen_theorem_1_1.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). J. R. Chen, On the representation of a larger even integer as the sum of a prime and the product of at most two primes, Sci. Sinica 16 (1973), 157–176 (Chen's theorem; its proof via Chen's switching principle / sieve methods gives the classical quantitative lower bound ≫ X/(log X)^2 for the count of Chen primes up to X in any fixed primitive residue class — see e.g. H. Halberstam and H.-E. Richert, Sieve Methods, Academic Press, 1974, for the sieve machinery). K. Matomäki and X. Shao, for the base statement (platform milestone Dubner.matomaki_shao_theorem_1_2). L. Grimmelt and J. Teräväinen, for the exceptional-set density bound the reduction uses (platform milestone Dubner.grimmelt_teravainen_theorem_1_1, itself open and not used as a free hypothesis here — it is folded into the variation). Origin of this statement: it is the missing step of a reduction of Dubner.matomaki_shao_theorem_1_2. The reduction proves that statement's exact Lean formalization from the variation by an elementary pigeonhole argument: the map q ↦ N - q is injective, so if the Chen primes ≡ 5 mod 6 up to N outnumber the exceptions to the binary Chen-Goldbach property among the m ≡ 4 mod 6 up to N, some q avoids the exceptional set, giving the ternary representation.

import Mathlib
import Definitions.hex_cf.hex_e3.Def_Dubner_TwinPrimes

set_option autoImplicit false

namespace LefebvreVariations

theorem matomaki_shao_counting_comparison :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      {m : ℕ | m ≤ N ∧ m % 6 = 4 ∧
          ¬ ∃ p q : ℕ, Dubner.IsChenPrime p ∧ Dubner.IsChenPrime q ∧ m = p + q}.ncard <
        {q : ℕ | q ≤ N ∧ q % 6 = 5 ∧ Dubner.IsChenPrime q}.ncard := by
  sorry

end LefebvreVariations
