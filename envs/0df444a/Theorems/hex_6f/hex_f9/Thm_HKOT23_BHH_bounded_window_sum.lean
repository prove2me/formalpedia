-- Prove2me | Theorems.hex_6f.hex_f9.Thm_HKOT23_BHH_bounded_window_sum
-- name    : HKOT23.BHH.bounded_window_sum
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:35.151308+00:00
-- url     : https://prove2.me/theorems/6ff94366-f353-5e23-afa0-a7a1989625fb
-- title:
--   A nonnegative window sum is controlled by its multiplicity
-- statement:
--   Let $I$ be a finite index set, $W_i\subseteq I$ a family of finite windows, and $f:I\to\mathbb R$ satisfy $f(j)\ge0$. Let $L\in\mathbb R$ satisfy $\#\{i:j\in W_i\}\le L$ for every $j\in I$. Then
--   $$\sum_{i\in I}\sum_{j\in W_i}f(j)\le L\sum_{j\in I}f(j).$$
--
--   This converts bounds on window overlap into a global sum estimate in the martingale criterion.
-- source:
--   Local proved source: [Solutions/HKOT23NachtergaeleScalar.lean, lines 52–73](/home/krivi/internship/lean/Solutions/HKOT23NachtergaeleScalar.lean:52) (source module Solutions.HKOT23NachtergaeleScalar). Local nonnegative-sum counting lemma for the Nachtergaele martingale argument; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.bounded_window_sum {I : Type*} [Fintype I] [DecidableEq I]
    (window : I → Finset I) (f : I → ℝ) (hf : ∀ i,0 ≤ f i)
    (L : ℝ) (hcount : ∀ j,((Finset.univ.filter (fun i => j ∈ window i)).card:ℝ) ≤ L) :
    (∑ i,∑ j ∈ window i,f j) ≤ L*(∑ j,f j) := by sorry
