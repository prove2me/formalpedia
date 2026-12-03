-- Prove2me | Theorems.hex_99.hex_e2.Thm_CityEtM_etm_int
-- name    : CityEtM.etm_int
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T19:35:36.432065+00:00
-- url     : https://prove2.me/theorems/99e2f24d-121f-5e47-a6ce-5fc0cc42686d
-- title:
--   Encrypt-then-MAC has integrity of ciphertexts
-- statement:
--   If the encryption scheme is perfectly correct and honest tags verify, then for all budgets $q_E,q_V$ and every INT-CTXT adversary $A$ against Encrypt-then-MAC: $\mathrm{Adv}^{\mathrm{int}}_{\mathrm{EtM}}(A)\le q_V\cdot\mathrm{Adv}^{\mathrm{suf}}_{\mathrm{Mac}}(\mathrm{intRed}(A))$ (single-forgery SUF-CMA).
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

namespace CityEtM

/-- **Encrypt-then-MAC has integrity of ciphertexts** (Bellare–Namprempre 2000). Let `Sc`
be a perfectly correct encryption scheme and `Mac` a MAC whose honest tags verify. For all
budgets `qE`, `qV` and every INT-CTXT adversary `A` against `EtM Sc Mac`, the advantage of
`A` is at most `qV` times the single-forgery SUF-CMA advantage of the fixed reduction
`intRed Sc Mac qE qV A`. -/
theorem etm_int (Sc : SE) (Mac : MAC Sc.C) (qE qV : ℕ)
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true)
    (A : OAdv ((EtM Sc Mac).M ⊕ (EtM Sc Mac).C) (Option (EtM Sc Mac).C ⊕ Bool) Unit) :
    advINT (EtM Sc Mac) qE qV A ≤ qV * advSUF Mac (intRed Sc Mac qE qV A) := by sorry

end CityEtM
