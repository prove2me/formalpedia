-- Prove2me | Theorems.hex_58.hex_62.Thm_PPSLattice_EventApprox_iidVec_bound
-- name    : PPSLattice.EventApprox.iidVec_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:28:19.971838+00:00
-- url     : https://prove2.me/theorems/586282f4-6374-5d80-86da-2b06d779a495
-- title:
--   Linear event error for independent sample vectors
-- statement:
--   If two distributions on one coordinate have additive event error ε, then the two laws of n independent coordinates have additive event error at most nε. The product laws are the mission’s concrete independent-vector PMFs.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

open PPSLattice
open scoped ENNReal BigOperators

theorem PPSLattice.EventApprox.iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by sorry
