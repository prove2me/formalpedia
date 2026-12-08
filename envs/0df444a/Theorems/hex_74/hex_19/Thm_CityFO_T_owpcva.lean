-- Prove2me | Theorems.hex_74.hex_19.Thm_CityFO_T_owpcva
-- name    : CityFO.T_owpcva
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:16:02.347422+00:00
-- url     : https://prove2.me/theorems/74191d05-e8bf-54ac-9ee2-17f2fb0de607
-- title:
--   T: OW-CPA implies OW-PCVA
-- statement:
--   Let $E$ be a PKE with nonempty coin space that is $s$-spread for some $s\ge0$, with correctness error $\delta$. For every adversary $A$ making at most $q_G$ random-oracle queries, $q_P$ plaintext-checking queries and $q_V$ ciphertext-validity queries on every path, $$\mathrm{Adv}^{\mathrm{ow\text{-}pcva}}_{\mathsf T[E,G]}(A)\le(q_G+q_P+1)\delta+q_V s+(q_G+q_P+1)\,\mathrm{Adv}^{\mathrm{ow\text{-}cpa}}_E(\mathsf{redT}_{E,q_G+q_P}(A)),$$ where $\mathsf{redT}$ is the fixed reduction of the definition file.
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (Theorem 3.1; constants are our own conservative accounting: PCO queries counted with G queries, one extra δ for the challenge message)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **T: OW-CPA ⇒ OW-PCVA (HHK17, Theorem 3.1).** For every `s`-spread scheme `E` with
correctness error `δ` and every adversary making at most `q_G` random-oracle, `q_P`
plaintext-checking and `q_V` validity queries,
`Adv^{ow-pcva}_{T[E,G]}(A) ≤ (q_G + q_P + 1)·δ + q_V·s + (q_G + q_P + 1)·Adv^{ow-cpa}_E(redT A)`.
(With `q_V = 0` and `s = 1` this is the OW-PCA statement.) -/
theorem T_owpcva {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Nonempty RC] [Fintype M]
    [DecidableEq M] [DecidableEq CT] (E : PKE KC RC PK SK M CT) (s : ℝ) (hs0 : 0 ≤ s) (hs : E.Spread s)
    (qG qP qV : ℕ) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M)
    (hG : A.Bounded owIsG qG) (hP : A.Bounded owIsP qP) (hV : A.Bounded owIsV qV) :
    advOW (TF E) A ≤
      (qG + qP + 1 : ℝ) * corrErr E + qV * s +
        (qG + qP + 1 : ℝ) * advOWCPA E (redT E (qG + qP) A) := by sorry
end CityFO
