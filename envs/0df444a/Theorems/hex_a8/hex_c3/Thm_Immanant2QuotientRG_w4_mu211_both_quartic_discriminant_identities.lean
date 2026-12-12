-- Prove2me | Theorems.hex_a8.hex_c3.Thm_Immanant2QuotientRG_w4_mu211_both_quartic_discriminant_identities
-- name    : Immanant2QuotientRG.w4_mu211_both_quartic_discriminant_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:50.438599+00:00
-- url     : https://prove2.me/theorems/a8c38da0-026a-5c4c-9bdc-b3e70e6e809d
-- title:
--   W4 mu211 both quartic discriminant identities: Theorem 29 (EXACT Z[s] QUARTIC DISCRIMINANT IDENTITIES FOR mu = (2,1,1), BOTH PARITIES):
-- statement:
--   Theorem 29 (EXACT Z[s] QUARTIC DISCRIMINANT IDENTITIES FOR mu = (2,1,1), BOTH PARITIES):
--       Directly verifies coefficient-for-coefficient in Z[s] that Delta_4(a0,b0,c0,d0,e0) equals
--       the exact factored degree-30/31 expressions with irreducible cores k_even_w4 and k_odd_w4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.w4_mu211_both_quartic_discriminant_identities` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L637-L659

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w4_mu211_both_quartic_discriminant_identities :
    let e2 := polyAk 2; let e6 := polyAk 6; let e10 := polyAk 10; let e14 := polyAk 14
    let o4 := polyAk 4; let o8 := polyAk 8; let o12 := polyAk 12; let o16 := polyAk 16
    let ae := polyProd [e2, e6, e10, e14]
    let be := polyProd [[-8], [3, 2], e2, e6, e10]
    let ce := polyProd [[8], [5, 2], [1, 6], e2, e6]
    let de := polyProd [[-32], [-1, 2], [3, 2], [5, 2], e2]
    let ee := polyProd [[16], [-1, 2], [1, 2], [3, 2], [5, 2]]
    let fe := polyProd [[-268435456], polyPow [0, 1] 2, [-3, 1], [-1, 2], [3, 2],
                        polyPow [5, 2] 2, polyPow e2 3, polyPow e6 2, e10, k_even_w4]
    let ao := polyProd [o4, o8, o12, o16]
    let bo := polyProd [[-8], [3, 2], o4, o8, o12]
    let co := polyProd [[8], [5, 2], [1, 6], o4, o8]
    let do_ := polyProd [[-32], [-1, 2], [3, 2], [5, 2], o4]
    let eo := polyProd [[16], [-1, 2], [1, 2], [3, 2], [5, 2]]
    let fo := polyProd [[-268435456], [-2, 1], [-1, 1], [-1, 2], [3, 2],
                        polyPow [5, 2] 2, polyPow o4 3, polyPow o8 2, o12, k_odd_w4]
    polyTrim (polyQuarticDisc ae be ce de ee) = polyTrim fe ∧
    polyTrim (polyQuarticDisc ao bo co do_ eo) = polyTrim fo := by sorry
