-- Prove2me | Theorems.hex_8d.hex_07.Thm_Rank2Sha_curve389a1_kuriharaNumber_eq_const_mul_tameDiscriminant
-- name    : Rank2Sha.curve389a1_kuriharaNumber_eq_const_mul_tameDiscriminant
-- status  : Open
-- author  : @barindersbanwait
-- created : 2026-11-27T11:57:16.446875+00:00
-- url     : https://prove2.me/theorems/8d0757cd-8555-43ee-8bf7-7126867be8ef
-- title:
--   One constant per prime: $\delta_{l_1l_2} = C_p\,M(l_1,l_2)$ for 389a1 at ordinary non-anomalous $p$ (K-det)
-- statement:
--   Let $E$ be the elliptic curve $y^2 + y = x^3 + x^2 - 2x$ over $\mathbb{Q}$ (LMFDB 389.a1), with the basis $P_1 = (0,0)$, $P_2 = (-1,1)$ of $E(\mathbb{Q})$. For a prime $p$, a **Kolyvagin prime** for $p$ is a prime $l \ne 389$ with $l \equiv 1 \pmod p$ such that $E(\mathbb{F}_l)[p]$ is cyclic of order $p$.
--
--   For distinct Kolyvagin primes $l_1, l_2$ for $p$, the **Kurihara number** is
--
--   $$
--   \delta_{l_1 l_2} = \sum_{a \in (\mathbb{Z}/l_1l_2\mathbb{Z})^\times} \Big[ \frac{a}{l_1 l_2} \Big]^+ \lambda_{l_1}(a)\, \lambda_{l_2}(a) \in \mathbb{F}_p ,
--   $$
--
--   where $[r]^+$ is the plus modular symbol of $E$ normalised by $\Omega^+ = \int_{E(\mathbb{R})}|\omega|$ and $\lambda_l$ is the discrete logarithm modulo $l$ to the least primitive root, reduced modulo $p$.
--
--   For distinct Kolyvagin primes $l_1, l_2$ for $p$, the **tame discriminant** is
--
--   $$
--   M(l_1, l_2) = h_{l_1}(P_1,P_1)\,h_{l_2}(P_2,P_2) + h_{l_1}(P_2,P_2)\,h_{l_2}(P_1,P_1) - 2\,h_{l_1}(P_1,P_2)\,h_{l_2}(P_1,P_2) \in \mathbb{F}_p ,
--   $$
--
--   where $h_l(P,Q) = \lambda_l\big(\tau_l((\#E(\mathbb{F}_l)/p)\,\bar P, \bar Q)\big)$, $\tau_l$ is the Tate–Lichtenbaum pairing $E(\mathbb{F}_l)[p] \times E(\mathbb{F}_l)/p \to \mathbb{F}_l^\times/(\mathbb{F}_l^\times)^p$, and $\lambda_l$ is the discrete logarithm modulo $l$ to the least primitive root, reduced modulo $p$.
--
--   The statement: for every prime $p \ge 5$ with $p \ne 389$ at which $a_p = p + 1 - \#E(\mathbb{F}_p)$ satisfies $a_p \not\equiv 0$ and $a_p \not\equiv 1 \pmod p$ (good ordinary, not anomalous), there is a constant $C_p \in \mathbb{F}_p$ such that for all distinct Kolyvagin primes $l_1, l_2$ for $p$,
--
--   $$
--   \delta_{l_1 l_2} = C_p \, M(l_1, l_2) \quad \text{in } \mathbb{F}_p .
--   $$
--
--   Status: refereed, not formalized. A written argument derives it from R. Sakamoto, *p-Selmer group and modular symbols* (Doc. Math. 27 (2022)), Theorems 1.2, 1.5 and 3.14, from Mazur and Rubin, *Kolyvagin systems*, Definition 1.2.2 and Lemma 1.2.1 (the finite-singular map at a Kolyvagin prime), and from Bruin's comparison of the Weil and Tate–Lichtenbaum pairings (J. Théor. Nombres Bordeaux 23 (2011), Theorem 4.1). Two independent referee passes (2026-11-27) found it correct with corrections that do not change the statement. The argument uses that $E(\mathbb{Q}) \cong \mathbb{Z}^2$, that the mod $p$ representation of $E$ is surjective, and that the Tamagawa numbers of $E$ are $1$.
--
--   The constant depends on $p$. By the existence of Kolyvagin primes with $M(l_1,l_2) \ne 0$ (`Rank2Sha.curve389a1_tameDiscriminant_ne_zero`) it is unique. At each such $p$ the identity $\delta_{l_1l_2} = M(l_1,l_2)$ for all pairs, which is the open statement `Rank2Sha.curve389a1_kurihara_mazurTate` at $p$, is therefore equivalent to the same identity for one pair with $M(l_1,l_2) \ne 0$. Computed: $C_p = 1$ at every $p$ tested ($178$ pairs at $p \le 37$).
--
--   **Formalization Note** Primality of $p$, $l_1$, $l_2$ is an instance argument `[Fact _.Prime]`. The point count $\#E(\mathbb{F}_p)$ is `pointCount389 p`; the two conditions on it say that $a_p = p + 1 - \#E(\mathbb{F}_p)$ is neither $0$ nor $1$ modulo $p$. The Kurihara number, the tame discriminant and the Kolyvagin primes are those of the definition `Rank2Sha_Kurihara389`; their agreement with the objects of the literature is a computation recorded in the definitions `Rank2Sha_PlusSymbol389` and `Rank2Sha_TatePairing`, not a proof.
-- source:
--   R. Sakamoto, p-Selmer group and modular symbols, Doc. Math. 27 (2022), 1891-1922, Theorems 1.2, 1.5 and 3.14 ; B. Mazur, K. Rubin, Kolyvagin systems, Mem. Amer. Math. Soc. 168 (2004), no. 799, Definition 1.2.2 and Lemma 1.2.1 ; P. Bruin, The Tate pairing for abelian varieties over finite fields, J. Théor. Nombres Bordeaux 23 (2011), 323-328, Theorem 4.1

import Mathlib
import Definitions.hex_95.hex_2b.Def_Rank2Sha_Kurihara389

namespace Rank2Sha
theorem curve389a1_kuriharaNumber_eq_const_mul_tameDiscriminant :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p ≠ 389 →
      (pointCount389 p : ZMod p) ≠ 0 → (pointCount389 p : ZMod p) ≠ 1 →
        ∃ C : ZMod p, ∀ (l₁ l₂ : ℕ) [Fact l₁.Prime] [Fact l₂.Prime], l₁ ≠ l₂ →
          IsKolyvaginPrime p l₁ → IsKolyvaginPrime p l₂ →
            kuriharaNumber389 p l₁ l₂ = C * tameDiscriminant389 p l₁ l₂ := by sorry
end Rank2Sha
