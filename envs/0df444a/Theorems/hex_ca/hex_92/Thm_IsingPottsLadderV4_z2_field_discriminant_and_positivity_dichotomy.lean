-- Prove2me | Theorems.hex_ca.hex_92.Thm_IsingPottsLadderV4_z2_field_discriminant_and_positivity_dichotomy
-- name    : IsingPottsLadderV4.z2_field_discriminant_and_positivity_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:52.41989+00:00
-- url     : https://prove2.me/theorems/ca925ab8-f11c-5493-8a1e-761862d42466
-- title:
--   Z2 field discriminant and positivity dichotomy: Theorem 1b (Strict Simplicity & Full Rational Positivity Dichotomy for Arbitrary Field `h` and Coupling `β`):
-- statement:
--   Theorem 1b (Strict Simplicity & Full Rational Positivity Dichotomy for Arbitrary Field `h` and Coupling `β`):
--       For ALL positive rationals `w = wn/wd > 0` (`e^β`) and `u = un/ud > 0` (`e^h`), the cleared-denominator
--       transfer matrix `T = [[wn^2*un^2, wd^2*un*ud], [wd^2*un*ud, wn^2*ud^2]]` satisfies:
--       1. Strict Perron-Frobenius simplicity: `disc(T) > 0` universally.
--       2. Strictly positive trace: `tr(T) > 0` universally.
--       3. Exact determinant factorization: `det(T) = un^2 * ud^2 * (wn^4 - wd^4)`.
--       4. Complete three-way positivity dichotomy (`wn > wd` pos-def, `wn = wd` rank-1, `wn < wd` indefinite).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.z2_field_discriminant_and_positivity_dichotomy` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L307-L378

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.z2_field_discriminant_and_positivity_dichotomy
    (wn wd un ud : Int) (hwn : 0 < wn) (hwd : 0 < wd) (hun : 0 < un) (hud : 0 < ud) :
    let T : Mat2 := ⟨wn * wn * un * un, wd * wd * un * ud, wd * wd * un * ud, wn * wn * ud * ud⟩
    let disc := (T.m00 - T.m11) * (T.m00 - T.m11) + 4 * T.m01 * T.m10
    0 < disc ∧
    0 < mat2Tr T ∧
    mat2Det T = un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) ∧
    (wd < wn → 0 < mat2Det T) ∧
    (wn = wd → mat2Det T = 0) ∧
    (wn < wd → mat2Det T < 0) := by sorry
