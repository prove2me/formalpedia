-- Prove2me | Theorems.hex_87.hex_fb.Thm_Immanant2QuotientRG_w3_all_4_cubic_discriminant_identities
-- name    : Immanant2QuotientRG.w3_all_4_cubic_discriminant_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:38.041931+00:00
-- url     : https://prove2.me/theorems/87fbcdb8-de2e-575f-9eb1-12c2a8add52e
-- title:
--   W3 all 4 cubic discriminant identities: Theorem 27 (EXACT Z[s] CUBIC DISCRIMINANT IDENTITIES FOR ALL 4 w=3 CASES):
-- statement:
--   Theorem 27 (EXACT Z[s] CUBIC DISCRIMINANT IDENTITIES FOR ALL 4 w=3 CASES):
--       Directly verifies coefficient-for-coefficient in Z[s] that the cleared cubics for
--       mu in {(2,1), (3)} (both parities of c(s)) have the exact factored discriminants stated in Theorem 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.w3_all_4_cubic_discriminant_identities` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L562-L598

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w3_all_4_cubic_discriminant_identities :
    let e2 := polyAk 2; let e6 := polyAk 6; let e10 := polyAk 10
    let o4 := polyAk 4; let o8 := polyAk 8; let o12 := polyAk 12
    -- (2,1) even
    let a21e := polyProd [e2, e6, e10]
    let b21e := polyProd [[-6], [1, 2], e2, e6]
    let c21e := polyProd [[12], [-1, 2], [3, 2], e2]
    let d21e := polyProd [[-8], [-1, 2], [1, 2], [3, 2]]
    let f21e := polyProd [[-110592], [-1, 2], [3, 2], polyPow e2 2, e6, w3_21_even_core]
    -- (2,1) odd
    let a21o := polyProd [o4, o8, o12]
    let b21o := polyProd [[-6], [1, 2], o4, o8]
    let c21o := polyProd [[12], [-1, 2], [3, 2], o4]
    let d21o := polyProd [[-8], [-1, 2], [1, 2], [3, 2]]
    let f21o := polyProd [[-110592], [-1, 2], [3, 2], polyPow o4 2, o8, w3_21_odd_core]
    -- (3,) even
    let a3e := polyProd [e2, e6, e10]
    let b3e := polyProd [[-6], [-3, 2], e2, e6]
    let c3e := polyProd [[12], [-3, 2], [-1, 2], e2]
    let d3e := polyProd [[-8], [-3, 2], [-1, 2], [1, 2]]
    let f3e := polyProd [[-55296], [0, 1], [5, 1], [-1, 2], polyPow [1, 1] 2, polyPow [4, 1] 2,
                         polyPow [-3, 2] 2, polyPow e2 2, e6]
    -- (3,) odd
    let a3o := polyProd [o4, o8, o12]
    let b3o := polyProd [[-6], [-3, 2], o4, o8]
    let c3o := polyProd [[12], [-3, 2], [-1, 2], o4]
    let d3o := polyProd [[-8], [-3, 2], [-1, 2], [1, 2]]
    let f3o := polyProd [[-55296], [-1, 2], polyPow [2, 1] 2, polyPow [3, 1] 2,
                         polyPow [-3, 2] 2, polyPow o4 2, o8, [2, 5, 1]]
    polyTrim (polyCubicDisc a21e b21e c21e d21e) = polyTrim f21e ∧
    polyTrim (polyCubicDisc a21o b21o c21o d21o) = polyTrim f21o ∧
    polyTrim (polyCubicDisc a3e b3e c3e d3e) = polyTrim f3e ∧
    polyTrim (polyCubicDisc a3o b3o c3o d3o) = polyTrim f3o := by sorry
