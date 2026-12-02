-- Prove2me | Theorems.hex_80.hex_f3.Thm_EmulationTaskReadout_mixed_error_overlap
-- name    : EmulationTaskReadout.mixed_error_overlap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:12.926103+00:00
-- url     : https://prove2.me/theorems/80f38525-09a9-559e-b3ba-52ba77f9fadc
-- title:
--   Overlap of two binary records with a shared erasure mask
-- statement:
--   Two binary words of length $n$ are compatible with one common erasure mask of size at most $s$ and one received word having at most $e$ discrepancies from each word outside the mask if and only if the original words have Hamming distance at most $2e+s$. Discrepancies on masked coordinates do not enter either count.
-- source:
--   Mixed-mask exercise based on R. W. Hamming, Error Detecting and Error Correcting Codes (1950), Part II, pp. 154–156, https://doi.org/10.1002/j.1538-7305.1950.tb00463.x .

import Mathlib.InformationTheory.Hamming

namespace EmulationTaskReadout
theorem mixed_error_overlap (n e s : Nat) (u v : Fin n → Bool) :
    (∃ (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s ∧
      ((Finset.univ \ mask).filter (fun i => u i ≠ y i)).card ≤ e ∧
      ((Finset.univ \ mask).filter (fun i => v i ≠ y i)).card ≤ e) ↔
    hammingDist u v ≤ 2 * e + s := by sorry
end EmulationTaskReadout
