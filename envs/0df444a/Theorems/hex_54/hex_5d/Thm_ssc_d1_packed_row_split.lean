-- Prove2me | Theorems.hex_54.hex_5d.Thm_ssc_d1_packed_row_split
-- name    : ssc_d1_packed_row_split
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:13.650206+00:00
-- url     : https://prove2.me/theorems/545d930e-195b-5df0-afd6-8ed64f0f679a
-- title:
--   Decomposition of a complete packed port row
-- statement:
--   At a nonzero active grid node, an entire row of the actual port matrix is the exact local row plus a sum of weighted tile moments. Nonzero coefficients target this row's group, originate in a different group of the same packet, and work for every column assignment.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, modes for interactions between groups. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_79.hex_68.Def_SscTiles

theorem ssc_d1_packed_row_split {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ}
    (hom : Ssc.D1.dyadicIntegers →+* R) (place : Fin n → K × Fin (2^a)) (inj : Function.Injective place)
    (symbols : K → Fin r × Fin r) (shift : Ssc.D1.Grid a) (nonzero : shift≠0)
    (i : Fin a) (level : Ssc.D1.gridLevel shift=i.val) (p : ℕ) (z : R) (zero : (2:R)^(p+1)=0) (e : Fin n) :
    let W := Ssc.D1.portWeight hom place shift z e
    let groups := Ssc.D1.tileGroups (i:=i.val) symbols
    let dest := (groups (Ssc.D1.tileAt place i.val e)).1
    ∃ Q : Ssc.D1.Tile K i.val → ℕ → R,
      (∀ t, (place e).1≠t.1 ∨ dest≠(groups t).1 ∨ dest=(groups t).2 → ∀ b, Q t b=0) ∧
      ∀ X : Fin n → R, ∑ j, W j*X j =
        (∑ j, if dest=(groups (Ssc.D1.tileAt place i.val j)).2 then W j*X j else 0) +
          ∑ t, (Finset.range p).sum (fun b => Q t b*((2:R)^(b+1)*Ssc.D1.tileMoment place i.val t b X)) := by sorry
