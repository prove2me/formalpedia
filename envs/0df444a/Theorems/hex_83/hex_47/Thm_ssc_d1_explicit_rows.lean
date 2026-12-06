-- Prove2me | Theorems.hex_83.hex_47.Thm_ssc_d1_explicit_rows
-- name    : ssc_d1_explicit_rows
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:12.290153+00:00
-- url     : https://prove2.me/theorems/8347e92b-a601-5a40-a7e8-cc967ae0a79f
-- title:
--   Explicit full coefficient table for a recursive sample
-- statement:
--   The computed crossing table, at a common diagonal value, satisfies every support and linear identity required by the packed tensor-network recursion, for all source assignments simultaneously.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, construction of packet coefficients. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_08.hex_f2.Def_SscExplicitRows

theorem ssc_d1_explicit_rows {X R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (hom : Ssc.D1.dyadicIntegers →+* R)
    (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (integer : ℤ → X) (cast : ∀ k : ℤ, read (integer k)=(k:R)) (p : ℕ) (prec : (2:R)^p=0)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val) (z diagonal : X)
    (onDiag : read diagonal=(Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
      (some (Ssc.D1.packetCenter a+shift))).eval₂ hom (read z)) :
    L.RowExpansion p (Ssc.D1.portWeight hom L.place shift (read z))
      (fun e t b => read (L.explicitTable ops integer shift p z diagonal e t b)) := by sorry
