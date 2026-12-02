-- Prove2me | Theorems.hex_49.hex_24.Thm_CityCBC_main
-- name    : CityCBC.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:50:54.804334+00:00
-- url     : https://prove2.me/theorems/49240ee1-f6e2-5b59-b355-de43decd7a20
-- title:
--   CBC-MAC is a PRF on prefix-free messages
-- statement:
--   There is a black-box subroutine $\mathrm{impl}$, answering one message query with at most $\ell$ block-function queries and fixed before the block function, such that for every distinguisher $D$ with at most $q$ queries, the simulated distinguisher $D^{\mathrm{impl}}$ makes at most $q\ell$ queries, and if $D$'s queries are nonempty and prefix-free then for every keyed family $F : K \to G \to G$ with $K$ nonempty, $$\mathrm{Adv}(D;\ \mathrm{CBC\text{-}MAC}_{F_k},\ \text{random function}) \le \mathrm{Adv}^{\mathrm{prf}}_F(D^{\mathrm{impl}}) + \frac{q\ell\,(q\ell-1)}{2|G|}.$$
-- source:
--   Bellare–Kilian–Rogaway, JCSS 61(3) 2000, https://doi.org/10.1006/jcss.1999.1694; Petrank–Rackoff 2000, https://doi.org/10.1007/s001450010009

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

open CityCBC

/-- **CBC-MAC is a PRF on prefix-free messages** (Bellare–Kilian–Rogaway; Petrank–Rackoff).
There is a black-box reduction, fixed before the block function: a subroutine `impl` that
answers one message query with at most `ℓ` block-function queries. For every
distinguisher `D` with at most `q` queries, the simulated distinguisher
`D.simulate impl` makes at most `qℓ` queries, and if `D`'s queries are nonempty and
prefix-free then for every keyed family `F : K → G → G`,
`Adv(D; CBC-MAC_F, random function) ≤ Adv^prf_F(D.simulate impl) + qℓ (qℓ - 1) / (2 |G|)`. -/
theorem CityCBC.main {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (q ℓ : ℕ) :
    ∃ impl : Msg G ℓ → OComp G G G, (∀ x, (impl x).QueryBounded ℓ) ∧
      ∀ D : Dist (Msg G ℓ) G, D.QueryBounded q →
        (D.simulate impl).QueryBounded (q * ℓ) ∧
        (NonemptyQueries D → PrefixFree D →
          ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
            adv D (fun k => cbcMac (F k)) (fun R : Msg G ℓ → G => R)
              ≤ prfAdv F (D.simulate impl)
                + ((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G)) := by
  sorry
