-- Prove2me | Theorems.hex_6b.hex_ef.Thm_P07PureActualSpectrum
-- name    : P07PureActualSpectrum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:08:52.534461+00:00
-- url     : https://prove2.me/theorems/6bef622f-c4ca-590a-a200-b2547a6401aa
-- title:
--   Complete joint coefficient-rank and multiplication-rank spectrum for pure (2,2) forms over F₂
-- statement:
--   Let A = F₂[x₁,…,x₈]/(x₁²,…,x₈²), with the variables divided into two groups of four. For each homogeneous quartic of bidegree (2,2), take the rank of its 6-by-6 coefficient matrix in complementary-pair coordinates and the rank of multiplication by the quartic on A. The possible rank pairs are exactly the 29 pairs listed in the accompanying definition. In particular, for coefficient rank 5 the multiplication ranks are exactly 38, 40, 42 and 44. This is a complete finite-model classification; it does not imply an Extended Frege lower bound.
-- source:
--   P07 rank-five submodel research record, 2026-12-05; the accompanying proof extends the classification to all coefficient ranks.

import Definitions.hex_a2.hex_f8.Def_P07PureFinal

theorem P07PureActualSpectrum (z : ℕ × ℕ) :
    (∃ f : P07BlockBridge.Support → ZMod 2, P07BlockBridge.Pure22 f ∧
      ((P07SupportRank.compressedBlock f (0,2)).rank, (P07BlockBridge.multiplication f).rank) = z) ↔
      z ∈ PlaneProof.spectrum := by sorry
