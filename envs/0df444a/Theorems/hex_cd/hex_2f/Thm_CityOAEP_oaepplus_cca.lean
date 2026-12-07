-- Prove2me | Theorems.hex_cd.hex_2f.Thm_CityOAEP_oaepplus_cca
-- name    : CityOAEP.oaepplus_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.198756+00:00
-- url     : https://prove2.me/theorems/cd2f99d5-410a-5069-8bb4-8487b270bdd8
-- title:
--   OAEP+ is IND-CCA2 under one-wayness
-- statement:
--   Let $F$ be a correct trapdoor-permutation family on $(M\times Z)\times R$. For all $q_G,q_{H'},q_H,q_D$ and every adversary $A$ making at most $q_G,q_{H'},q_H$ queries to $G,H',H$ and at most $q_D$ decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{OAEP+}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}(\mathsf{plusRed}(A))+\frac{2(q_{H'}+q_D)}{|Z|}+\frac{2(q_D+1)(q_G+q_{H'}+1)}{|R|},$$
--   where $\mathsf{plusRed}(A)$ runs $A$ with the inversion instance as challenge ciphertext, answers decryption queries with the plaintext extractor over the $H'$-log, and searches candidate pairs $(r,s)$ from the logs for a preimage. Shoup assumes without loss of generality that each $H'$-query $(r,m)$ is preceded by the $G$-query $r$; this game does not enforce that, so his $q_G$ becomes $q_G+q_{H'}$ (an adversary can guess $r^*$ through $H'$ alone), and the extra $+1$ covers decryption queries that hit $r^*$.
--
--   **Formalization Note** $M,Z,R$ are finite additive groups (bit strings with XOR are the case of $\mathbb F_2$-vector spaces). Probabilities are normalized counts over finite coin types (`prob`). The random oracles are uniformly random functions sampled with the game's coins. Budgets are enforced by the game: only the first $q_G,q_{H'},q_H,q_D$ queries of each kind are answered. The advantage is $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|=2|\Pr[\text{win}]-\tfrac12|$, so every term of the paper's bound is doubled. The reductions are fixed definitions in `Def_CityOAEP`, applied to the quantified $F$ and $A$.
-- source:
--   V. Shoup, OAEP reconsidered, CRYPTO 2001 / J. Cryptology 15(4), 2002, https://eprint.iacr.org/2000/060 (Theorem 3, bound (29); the term $q_G$ of (29) becomes $q_G+q_{H'}+1$ here, see the note)

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **OAEP+ is IND-CCA2 under one-wayness** (Shoup, *OAEP Reconsidered*, main theorem on
OAEP+, bound (29)). For a correct trapdoor permutation `F` and every adversary `A` with at
most `qG`, `qH'`, `qH` answered queries to `G`, `H'`, `H` and `qD` answered decryption
queries,
`Adv^{cca}(A) ≤ 2 · Adv^{ow}(plusRed A) + 2 (qH' + qD) / |Z| + 2 (qD + 1)(qG + qH' + 1) / |R|`,
where the fixed inverter `plusRed` answers decryption queries with the plaintext extractor
and searches the logged candidate pairs. Shoup assumes w.l.o.g. that every `H'`-query
`(r, m)` is preceded by the `G`-query `r`; here `H'`-queries are counted separately, so his
`q_G` becomes `qG + qH'` (without this, an adversary guessing `r*` via `H'` alone breaks the
bound for small `R`); the extra `+ 1` absorbs decryption queries that hit `r*`. -/
theorem oaepplus_cca {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) :
    advPlus F qG qH' qH qD A ≤
      2 * advOW F (plusRed F qG qH' qH qD A) + 2 * ((qH' : ℝ) + qD) / Fintype.card Z +
        2 * ((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R := by
  sorry

end CityOAEP
