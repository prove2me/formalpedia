-- Prove2me | Theorems.hex_8d.hex_b0.Thm_SparseRatInterp_radix_grid_scan
-- name    : SparseRatInterp.radix_grid_scan
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T17:38:42.240173+00:00
-- url     : https://prove2.me/theorems/8db0253e-476e-5095-b787-bce6008cb105
-- title:
--   A fixed RAM program scans an entire prepared radix grid
-- statement:
--   One fixed RAM program queries the blackbox at every point indexed by the radix digits of the row number, in increasing row order. Starting from the specified prepared registers, it uses at most (9n + 14)b^n + 4 instructions and makes zero factorization calls. Each row has a separate presence flag and a value cell. A missing answer stores zero and a false flag.
-- source:
--   Operational support for A. Chuyoon and A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, Lemma 2.5, p. 8, STOC 2027 manuscript #569, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/569.pdf. The program formalizes the product-grid evaluation step in the mission RAM model.

import Mathlib
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem radix_grid_scan :
    ∃ P : List BInstr,
      ∀ (K : Type) [Field K] (w n b : ℕ), 0 < b → 0 < w →
        n+b^n+16 < 2^(w-1) →
        ∀ (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
          (answer : (Fin n → K) → Option K),
          (∀ pt, bb 0 pt = answer (ptOf n pt)) →
          ∀ (wm : ℤ → BitVec w) (fm : ℤ → K),
            (wm (-2) = 1 ∧ (wm (-3)).toInt < 0 ∧ wm (-7) = 0 ∧
              wm (-8) = BitVec.ofNat w n ∧ wm (-9) = BitVec.ofNat w (b^n) ∧
              wm (-10) = 0 ∧ wm (-14) = BitVec.ofNat w n ∧
              wm (-15) = BitVec.ofNat w 16 ∧ (wm 1).toNat = b) →
            let point := fun (i : Fin (b^n)) (j : Fin n) => e (i.val / b^j.val % b)
            ∃ res,
              brun P fac e bb ((9*n+14)*b^n+4) wm fm = some res ∧ res.facCalls = 0 ∧
              res.queries.map (fun q => (q.1,ptOf n q.2)) =
                List.ofFn (fun i : Fin (b^n) => (0,point i)) ∧
              (∀ i : Fin (b^n), res.wm (16+i.val) =
                if (answer (point i)).isSome then 1 else 0) ∧
              ∀ i : Fin (b^n), res.fm ((n : ℤ)+i.val) = (answer (point i)).getD 0 := by sorry

end SparseRatInterp
