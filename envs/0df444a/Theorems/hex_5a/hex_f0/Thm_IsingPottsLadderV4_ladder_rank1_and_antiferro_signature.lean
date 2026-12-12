-- Prove2me | Theorems.hex_5a.hex_f0.Thm_IsingPottsLadderV4_ladder_rank1_and_antiferro_signature
-- name    : IsingPottsLadderV4.ladder_rank1_and_antiferro_signature
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:39:13.810957+00:00
-- url     : https://prove2.me/theorems/5af07e7f-1b0c-5392-8259-d6d188809163
-- title:
--   Ladder rank1 and antiferro signature
-- statement:
--   Theorem 4e (Non-Vacuous Rank-1 Outer-Product Factorization at `K_par = 0` & Antiferromagnetic Signature `(+,+,-,-)`):
--       1. At `x = 1` (`K_par = 0`): `ladderEntry 1 s i j = v_i * v_j` identically for all `(i, j)` with `v_2 = 1 ≠ 0`
--          (exact rank 1!), and at `xn = xd > 0`: `det(M_even_hom) = 0`, `mu1 = 0`, `mu2 = 0`, and `tr(M_even_hom) > 0`!
--       2. For `0 < xn < xd` (`K_par < 0`): explicitly proves the determinant identity
--          `d1 * d2 - 4 * xn^2 * xd^2 * yn * yd = yn * yd * (xn^2 - xd^2)^2 > 0`, `tr(M_even_hom) > 0`,
--          and BOTH odd eigenvalues `mu1 < 0` and `mu2 < 0` (exact signature `(+, +, -, -)`!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.ladder_rank1_and_antiferro_signature` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L1053-L1125

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_rank1_and_antiferro_signature
    (xn xd yn yd s : Int) (hxd : 0 < xd) (hyn : 0 < yn) (hyd : 0 < yd) :
    let d1 := yn * (xn * xn + xd * xd)
    let d2 := yd * (xn * xn + xd * xd)
    let mu1 := yn * (xn * xn - xd * xd)
    let mu2 := yd * (xn * xn - xd * xd)
    -- 1. Non-vacuous exact rank-1 outer product for ladderEntry 1 s
    (∀ i j : Fin 4, ladderEntry 1 s i j = ladderRank1Vec s i * ladderRank1Vec s j) ∧
    ladderRank1Vec s 2 = 1 ∧
    -- 2. At xn = xd: coupled determinant = 0, odd eigenvalues = 0, trace > 0 (exact rank 1)
    (xn = xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = 0 ∧
      mu1 = 0 ∧ mu2 = 0 ∧ 0 < d1 + d2) ∧
    -- 3. For 0 < xn < xd: coupled determinant > 0, trace > 0, mu1 < 0, mu2 < 0 -> signature (+,+,-,-)
    (0 < xn → xn < xd →
      d1 * d2 - 4 * xn * xn * xd * xd * yn * yd = yn * yd * (xn * xn - xd * xd) * (xn * xn - xd * xd) ∧
      0 < d1 * d2 - 4 * xn * xn * xd * xd * yn * yd ∧
      0 < d1 + d2 ∧
      mu1 < 0 ∧ mu2 < 0) := by sorry
