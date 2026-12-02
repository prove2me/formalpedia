-- Prove2me | Theorems.hex_c2.hex_ab.Thm_CityDMO_correct
-- name    : CityDMO.correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:41.111941+00:00
-- url     : https://prove2.me/theorems/c2ab9bd6-0b97-57ba-be9b-aecf018e0cdb
-- title:
--   Correctness of the DMO oblivious transfer
-- statement:
--   Let $P$ be a perfectly correct PIR. For every number of runs $k$, choice bit $\sigma$, sender bits $b_0,b_1$, receiver coins $w$ and sender coins $v$, the receiver of the DMO construction outputs $b_\sigma$.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **Correctness of the DMO construction.** The receiver always outputs the chosen bit. -/
theorem correct {n ℓ k : ℕ} (P : PIR n ℓ) (hP : P.Correct) (σ b₀ b₁ : Bool)
    (w : Fin k → RCoin P) (v : Fin k → SCoin P) :
    output P σ b₀ b₁ w v = if σ then b₁ else b₀ := by sorry

end CityDMO
