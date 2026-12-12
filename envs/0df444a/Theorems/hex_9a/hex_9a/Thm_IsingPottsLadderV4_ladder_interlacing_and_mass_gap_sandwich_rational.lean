-- Prove2me | Theorems.hex_9a.hex_9a.Thm_IsingPottsLadderV4_ladder_interlacing_and_mass_gap_sandwich_rational
-- name    : IsingPottsLadderV4.ladder_interlacing_and_mass_gap_sandwich_rational
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:59.187568+00:00
-- url     : https://prove2.me/theorems/9a9ac68d-a374-53c9-8801-2d09f5f7bb0e
-- title:
--   Ladder interlacing and mass gap sandwich rational
-- statement:
--   Theorem 4c (Universal Even-Odd Interlacing for ALL `y > 0` (`K_perp ∈ R`) & Exact Mass-Gap Sandwich for `y >= 1`):
--       1. For ALL ferromagnetic `x = xn/xd > 1` and ALL rung couplings `y = yn/yd > 0` (BOTH `K_perp >= 0` and `K_perp < 0`!):
--          - Rung-independent determinant `det(M_even_hom) = yn * yd * (xn^2 - xd^2)^2 > 0`;
--          - BOTH odd eigenvalues strictly interlace between `λ_even,-` and `λ_even,+`:
--            `pEvenHom(mu1) < 0` AND `pEvenHom(mu2) < 0` (zero even-odd level crossings for ALL `K_perp ∈ R`!).
--       2. For `y = yn/yd >= 1` (`K_perp >= 0`, hence `mu2 <= mu1`; by Theorem 4d identically for `K_perp <= 0`):
--          - Strict lower mass-gap bound: `pEvenHom(d1) = -4*xn^2*xd^2*yn*yd < 0`;
--          - Sharp upper mass-gap bound: `pEvenHom(hiCand) = 2*xn*xd*yn*(yn-yd)*(xn+xd)^2 >= 0` with `d1 + d2 <= 2*hiCand`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.ladder_interlacing_and_mass_gap_sandwich_rational` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L905-L990

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_interlacing_and_mass_gap_sandwich_rational
    (xn xd yn yd : Int) (hxd : 0 < xd) (hx : xd < xn) (hyn : 0 < yn) (hyd : 0 < yd) :
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    let d1  := yn * (xn * xn + xd * xd)
    let d2  := yd * (xn * xn + xd * xd)
    let hiCand := yn * (xn + xd) * (xn + xd)
    -- 1. Universal for ALL K_perp ∈ R (any yn > 0, yd > 0):
    d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
    0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
    pEvenHom xn xd yn yd mu1 = -2 * yn * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu1 < 0 ∧
    pEvenHom xn xd yn yd mu2 = -2 * yd * (yn + yd) * xd * xd * (xn * xn - xd * xd) ∧
    pEvenHom xn xd yn yd mu2 < 0 ∧
    -- 2. For K_perp >= 0 (yd <= yn): exact odd ordering & mass-gap sandwich
    (yd ≤ yn →
      mu2 ≤ mu1 ∧
      pEvenHom xn xd yn yd d1 = -4 * xn * xn * xd * xd * yn * yd ∧
      pEvenHom xn xd yn yd d1 < 0 ∧
      pEvenHom xn xd yn yd hiCand = 2 * xn * xd * yn * (yn - yd) * (xn + xd) * (xn + xd) ∧
      0 ≤ pEvenHom xn xd yn yd hiCand ∧
      d1 + d2 ≤ 2 * hiCand) := by sorry
