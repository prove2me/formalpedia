-- Prove2me | Theorems.hex_9a.hex_d4.Thm_ssc_d1_computed_rows
-- name    : ssc_d1_computed_rows
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.006562+00:00
-- url     : https://prove2.me/theorems/9ad48b94-9e35-5dac-864a-f8c0ea69931a
-- title:
--   Construction of the actual finite-ring port tables
-- statement:
--   In the actual dense two-level coefficient ring, the executable preprocessing reconstructs every packed port weight and all packet row coefficients from their input slots and a sample, satisfying all row identities of the contraction without an assumed diagonal or a supplied linear-system solution.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, uniform sample preprocessing. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_e7.hex_f3.Def_SscPortTables

theorem ssc_d1_computed_rows {f : Polynomial ℤ} (mon : f.Monic) (d t p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ k : Fin (d+1), low.get k=(f.coeff k.val : ZMod (2^p)))
    {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val)
    (z : Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) :
    let ops := Ssc.D1.RingCode.tower (t:=t) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
    let scalar := Ssc.D1.RingCode.towerScalar (t:=t) low
    let W := L.matrixCode ops p scalar shift z
    let Q := L.rowCode ops p scalar (fun j => scalar (j:ZMod (2^p))) shift z
    (∀ e j, read (W e j)=Ssc.D1.portWeight (Ssc.D1.scalarToSample f (t+1) p) L.place shift (read z) e j) ∧
      L.RowExpansion p (fun e j => read (W e j)) (fun e tile b => read (Q e tile b)) := by sorry
