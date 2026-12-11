-- Prove2me | Theorems.hex_c2.hex_cf.Thm_AllRLorentzKKTHamming_r4_complete_rational_certificate
-- name    : AllRLorentzKKTHamming.r4_complete_rational_certificate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:38:53.436353+00:00
-- url     : https://prove2.me/theorems/c2cf0fc5-89da-50a5-94f8-73e11f64c29c
-- title:
--   R4 complete rational certificate: r = 4 (K5-free) exact rational certificate at s0 = 13/4, Phi_3 <= 7273/10000, Phi = 8361/10000:
-- statement:
--   r = 4 (K5-free) exact rational certificate at s0 = 13/4, Phi_3 <= 7273/10000, Phi = 8361/10000:
--       cM > 0, cS > 0, discriminant cE^2 < 4*cS*c1, and Phi-monotonicity all hold!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.r4_complete_rational_certificate` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L171-L191

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.r4_complete_rational_certificate :
    -- s0 = 13/4 => s0 + 2 = 21/4 => c_tz = (21/4)^2 / 4 = 441/64
    -- p3 = 7273/10000 => c_tz * p3 = (441 * 7273) / 640000 = 3207393 / 640000
    let D0 : Int := 640000
    let ctp : Int := 3207393
    let P : Int := 8361; let Pd : Int := 10000
    -- cS * D0 = (169/16)*D0 - 2*ctp = 169*40000 - 2*3207393 = 345214 > 0
    let cS_sc : Int := 169 * 40000 - 2 * ctp
    -- cE * (D0 * Pd) = 2*P*(-9/4)*D0 - (169/32)*D0*Pd + 2*ctp*P
    let cE_sc : Int := -18 * P * 160000 - 169 * 20000 * Pd + 2 * ctp * P
    -- c1 * (D0 * Pd^2) = P*(26*P - 4*Pd)*(D0/4) - ctp*P^2
    let c1_sc : Int := P * (26 * P - 4 * Pd) * 160000 - ctp * P * P
    -- cM * (D0 * Pd^2) = P*(2*P - Pd)*(30/4)*D0 - ctp*P^2
    let cM_sc : Int := P * (2 * P - Pd) * 30 * 160000 - ctp * P * P
    -- dE * D0 = 2*(-9/4)*D0 + 2*ctp = -2880000 + 6414786 > 0!
    0 < cS_sc ∧ 0 < cM_sc ∧ cE_sc ^ 2 < 4 * cS_sc * c1_sc ∧
    (2880000 : Int) < 2 * ctp ∧
    D0 * Pd < (13 * D0 - 2 * ctp) * P ∧
    2 * ctp * P < (4 * P - Pd) * 30 * 160000 := by sorry
