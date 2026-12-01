-- Prove2me | Theorems.hex_65.hex_c1.Thm_LubyRackoff_main_red
-- name    : LubyRackoff.main_red
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:15:18.466552+00:00
-- url     : https://prove2.me/theorems/65c1e781-d7b7-583c-bf16-41ae967816ab
-- title:
--   Luby–Rackoff: PRF to PRP and strong PRP (explicit reduction)
-- statement:
--   Let $F:K\to(G\to G)$ be a keyed function family with $K$ finite and nonempty, $N=|G|$, and $q\in\mathbb N$. Write $\varepsilon(q)=q(q-1)/N+q(q-1)/(2N^2)$, and let $B_i$ be the hybrid reductions of `Def_LubyRackoffReduction`.
--
--   1. For every distinguisher $D$ making at most $q$ forward queries, each $B_{i,\omega}=\mathrm{prpRed}(F,3,D,i,\omega)$ makes at most $q$ oracle queries, and
--   $$\mathrm{Adv}^{\mathrm{prp}}_{\Psi(F_{\kappa_0},F_{\kappa_1},F_{\kappa_2})}(D)\le\sum_{i<3}\mathrm{Adv}^{\mathrm{prf}}_F(B_i)+\varepsilon(q).$$
--   2. For every distinguisher $D$ making at most $q$ forward or inverse queries, each $\mathrm{sprpRed}(F,4,D,i,\omega)$ makes at most $q$ oracle queries, and
--   $$\mathrm{Adv}^{\mathrm{sprp}}_{\Psi(F_{\kappa_0},\dots,F_{\kappa_3})}(D)\le\sum_{i<4}\mathrm{Adv}^{\mathrm{prf}}_F(B_i)+\varepsilon(q).$$
--
--   Keys $\kappa_i$ are independent and uniform, the ideal oracle is a uniform permutation of $G\times G$, and $\mathrm{Adv}^{\mathrm{prf}}_F(B_i)$ averages over the reduction's seed.
--
--   This is the classical Luby–Rackoff theorem. A secure PRF gives a secure (strong) PRP through 3 (4) Feistel rounds, with a security loss of the round count plus the birthday term.
--
--   **Formalization note.** The reduction is fixed in the statement. Asserting only that *some* $q$-query PRF distinguisher $B$ exists would be near-vacuous in this unbounded model, because such a $B$ may hard-code $F$ and reach advantage about $1-|K|/N^2$.
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_4a.hex_a7.Def_LubyRackoffReduction

namespace LubyRackoff

/-- Luby–Rackoff from a PRF, with an explicit hybrid reduction. For any keyed family
`F : K → G → G` and any `q`-query distinguisher `D`, the hybrid reductions
`prpRed F 3 D i` (resp. `sprpRed F 4 D i`) make at most `q` oracle queries and
* `prpAdvF F 3 D ≤ ∑_{i<3} Adv_PRF(prpRed F 3 D i) + q(q-1)/N + q(q-1)/(2N²)`,
* `sprpAdvF F 4 D ≤ ∑_{i<4} Adv_PRF(sprpRed F 4 D i) + q(q-1)/N + q(q-1)/(2N²)`,
where the PRF advantages average over the reductions' seeds. -/
theorem main_red {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) (q : ℕ) :
    (∀ D : Dist (G × G) (G × G), D.QueryBounded q →
      (∀ i ω, (prpRed F 3 D i ω).QueryBounded q) ∧
        prpAdvF F 3 D ≤ ∑ i : Fin 3, prfAdvR F (prpRed F 3 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) ∧
    (∀ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded q →
      (∀ i ω, (sprpRed F 4 D i ω).QueryBounded q) ∧
        sprpAdvF F 4 D ≤ ∑ i : Fin 4, prfAdvR F (sprpRed F 4 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) := by
  sorry

end LubyRackoff
