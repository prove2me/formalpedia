-- Prove2me | Theorems.hex_ca.hex_f9.Thm_HMBinPacking_flat_integer_feasibility_geometry
-- name    : HMBinPacking.flat_integer_feasibility_geometry
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:19:23.722916+00:00
-- url     : https://prove2.me/theorems/caf94340-ca29-41e8-a333-061d83b2ca1a
-- title:
--   A binary bounding box and the integral-point criterion for the flat packing polytope
-- statement:
--   For every high-multiplicity bin packing instance of binary length $L$, the flat polytope is closed, convex, and contained in $[-2^L,2^L]^D$, with $D\ge 1$. The rational radius $2^L$ has encoding length exactly $2L+7$. The instance is feasible if and only if this flat polytope contains an integer vector. The claim also covers empty residue polytopes and zero bins.
-- source:
--   Koana and Kumabe, High-Multiplicity Bin Packing is FPT, §2 (formulation of K and Lemmas 1 and 4) and §3 (application of Lemma 5 in the proof of Theorem 1).

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding

namespace HMBinPacking

theorem flat_integer_feasibility_geometry (I : Instance) :
    1 ≤ D I ∧ 1 ≤ (2 ^ inputLength I : ℚ) ∧ enc (2 ^ inputLength I : ℚ) = 2 * inputLength I + 7 ∧
    IsClosed (KFlat I) ∧ Convex ℝ (KFlat I) ∧
    (∀ y ∈ KFlat I, ∀ k, |y k| ≤ ((2 ^ inputLength I : ℚ) : ℝ)) ∧
    (Feasible I ↔ ∃ z : Fin (D I) → ℤ, zCast z ∈ KFlat I) := by sorry

end HMBinPacking
