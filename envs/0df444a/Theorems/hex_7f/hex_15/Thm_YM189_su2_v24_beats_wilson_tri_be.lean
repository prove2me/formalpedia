-- Prove2me | Theorems.hex_7f.hex_15.Thm_YM189_su2_v24_beats_wilson_tri_be
-- name    : YM189.su2_v24_beats_wilson_tri_be
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:07:19.263213+00:00
-- url     : https://prove2.me/theorems/7f15a855-b494-508a-9bc1-d4529514bf72
-- title:
--   Su2 v24 beats wilson tri be: Exact rational certification for SU(2) D4_Sym_Square at beta = 10655/100000 = 2131/20000:
-- statement:
--   Exact rational certification for SU(2) D4_Sym_Square at beta = 10655/100000 = 2131/20000:
--       1. Strictly satisfies V_24 contraction: c_1 = beta/(2*sqrt(3)) => 12*c_1^2 = beta^2,
--          440*c_1^2 + 84*c_1 < 3  <=>  84*beta/(2*sqrt(3)) < 3 - (440/12)*beta^2
--          <=>  14*sqrt(3)*beta < 3 - (110/3)*beta^2  <=>  3*196*beta^2 < (9 - 110*beta^2)^2 / 9?
--          Directly cleared by 3: 42*sqrt(3)*beta < 9 - 110*beta^2  <=>  5292*beta^2 < (9 - 110*beta^2)^2!
--       2. Strictly exceeds 2.983x Symanzik BE (1/28), 1.168x 1-link Poincare (sqrt(3)/19),
--          AND 1.278x unimproved D_4 Wilson-Tri 1-link BE (1/12)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM189.su2_v24_beats_wilson_tri_be` from `src/lean/Core.lean` (`ARR-2026-1RHJ8WJ8MT8HCTF2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for the Four-Dimensional D_4 O(a^2)-Improved Symanzik Square-Plaquette Action via Monochromatic", AIRR.SCIENCE record ARR-2026-1RHJ8WJ8MT8HCTF2, https://airr.science/papers/ARR-2026-1RHJ8WJ8MT8HCTF2/ — src/lean/Core.lean#L125-L144

theorem YM189.su2_v24_beats_wilson_tri_be :
    let p := 2131
    let q := 20000
    -- (a) 9*q^2 > 110*p^2 and 5292 * p^2 * q^2 < (9*q^2 - 110*p^2)^2  <=>  alpha_{V_24}(2131/20000) < 1!
    (110 * p * p < 9 * q * q) ∧
    (5292 * p * p * q * q < (9 * q * q - 110 * p * p) * (9 * q * q - 110 * p * p)) ∧
    -- (b) Strictly > 2.983 * (1/28) (Symanzik BE):
    (p * 28 * 1000 > 2983 * q) ∧
    -- (c) Strictly > 1.168 * (sqrt(3)/19) (1-link Poincare): (19*p*1000)^2 > 3*(1168*q)^2
    ((19 * p * 1000) * (19 * p * 1000) > 3 * (1168 * q) * (1168 * q)) ∧
    -- (d) Strictly > 1.278 * (1/12) (unimproved D_4 Wilson-Tri 1-link BE!):
    (p * 12 * 1000 > 1278 * q) := by sorry
