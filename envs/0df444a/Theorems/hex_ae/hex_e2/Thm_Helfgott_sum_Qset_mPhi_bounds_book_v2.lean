-- Prove2me | Theorems.hex_ae.hex_e2.Thm_Helfgott_sum_Qset_mPhi_bounds_book_v2
-- name    : Helfgott.sum_Qset_mPhi_bounds_book_v2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-10T16:22:08.522861+00:00
-- url     : https://prove2.me/theorems/aee2c8f6-1647-51aa-90ad-2e81ca432a01
-- title:
--   Numerical evaluation of the visible density sum (Helfgott 14.7 input)
-- statement:
--   The sum of mu^2(q)/phi(q) over the moduli q of the major arcs of height 150000, counting odd q <= 150000 and even q <= 300000 (the set Qset150 = Qset(150000)), lies in [13.597558, 13.59756]. This is the numerical input sum_Qset_mPhi = 2 * 6.798779... of Helfgott (14.7). mPhi(q) = mu^2(q)/phi(q) with mu^2(q) = 1 if q is squarefree and 0 otherwise.

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

noncomputable def mPhi (q : ℕ) : ℝ := (if Squarefree q then (1 : ℝ) else 0) / (Nat.totient q : ℝ)
noncomputable def qt (q : ℕ) : ℕ := if Even q then q else 2 * q
noncomputable def wrad (delta₀ R x : ℝ) (q : ℕ) : ℝ := delta₀ * R / (qt q * x)
noncomputable def arc (delta₀ R x : ℝ) (q b : ℕ) : Set ℝ :=
  Set.Ioo ((b : ℝ) / q - wrad delta₀ R x q) ((b : ℝ) / q + wrad delta₀ R x q)

noncomputable def Qset150 : Finset ℕ :=
  (Finset.Icc (1 : ℕ) 150000).filter (fun q => Odd q) ∪
    (Finset.Icc (1 : ℕ) 300000).filter (fun q => Even q)
theorem sum_Qset_mPhi_bounds_book_v2 :
    (13.597558 : ℝ) ≤ ∑ q ∈ Qset150, mPhi q ∧
      (∑ q ∈ Qset150, mPhi q) ≤ (13.59756 : ℝ) := by sorry

end Helfgott
