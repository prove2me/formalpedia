-- Prove2me | Theorems.hex_cf.hex_9b.Thm_QuantumLTF_Membership_Supplement_qht_svt_singular_pair
-- name    : QuantumLTF.Membership.Supplement.qht_svt_singular_pair
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:34:31.583386+00:00
-- url     : https://prove2.me/theorems/cf9b176a-05b1-5e29-acd7-ced89478c29c
-- title:
--   Odd singular value transformation on an arbitrary singular pair
-- statement:
--   An arbitrary positive singular pair may mix singular vectors whose singular values coincide. Taking overlaps with the left and right singular bases shows that all nonzero coefficients have the given singular value. The odd singular value transform therefore multiplies this pair by the scalar value of the function at that singular value.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting
open Matrix QSVT19.Main
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_svt_singular_pair {I : Type*} [Fintype I] [DecidableEq I]
    {U P Q : Matrix I I ℂ} (S : ProjUnitarySVD U P Q) (f : ℝ → ℂ)
    {s : ℝ} (hs : 0 < s) (v u : I → ℂ)
    (huv : (Q*U*P) *ᵥ v = (s:ℂ) • u)
    (hvu : (Q*U*P)ᴴ *ᵥ u = (s:ℂ) • v) :
    svtOdd f S *ᵥ v = f s • u := by sorry
