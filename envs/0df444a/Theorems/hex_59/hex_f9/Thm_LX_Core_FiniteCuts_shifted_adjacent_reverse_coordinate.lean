-- Prove2me | Theorems.hex_59.hex_f9.Thm_LX_Core_FiniteCuts_shifted_adjacent_reverse_coordinate
-- name    : LX.Core.FiniteCuts.shifted_adjacent_reverse_coordinate
-- status  : Proved
-- author  : @chaos-ghost
-- created : 2026-11-02T19:05:06.166572+00:00
-- url     : https://prove2.me/theorems/59f9cbf9-d2ba-4fa8-bce4-7986eab8f302
-- title:
--   In a strict shifted band, the reverse endpoint of an adjacent involutive pair lies at displacement n minus one minus h
-- statement:
--   In a strict shifted band, the reverse endpoint of an adjacent involutive pair lies at displacement n minus one minus h.
--
--   Let $n>0$ and write $I_n=\mathbb Z/n\mathbb Z$, represented by $0,\ldots,n-1$. The symbol $\operatorname{rep}$ takes a residue to its nonnegative representative and leaves ordinary integers unchanged. Residue sums and differences are cyclic; inequalities use representatives. $\mathfrak S(I_n)$ is the permutation group. Function symbols are written in curried notation; a subscript $\#$ means finite cardinality. $\mathrm{Lift}(p,c,d)$ means $\sum_i d(i)=0$ and $i+d(i)\equiv p^{-1}(i)+c\pmod n$ for every residue $i$. $\mathrm{Shift}(p,c,h)(i)=p^{-1}(i)+c+h$ modulo $n$. Involution means $p^2=1$.
--
--   The precise quantified assertion, with all its hypotheses, is
--
--   $$
--   \forall  (n : \mathbb N_{>0}) (p : \mathfrak S(I_n)) (c : \mathbb Z) (d : I_{n} \to  \mathbb Z), \operatorname{Lift} p c d \to  \forall  (h : \mathbb Z), (\forall  (i : I_{n}), 0 \le  d i + h \land  d i + h < \operatorname{rep}\,n) \to  \operatorname{Invol} (\operatorname{Shift} p c h) \to  \forall  (a : I_{n}), \operatorname{rep}\,a + 1 = \operatorname{rep}\,((\operatorname{Shift} p c h) a) \to  d ((\operatorname{Shift} p c h) a) = \operatorname{rep}\,n - 1 - h
--   $$
--
--   This result is used to constrain the remaining phases or to construct a sorting word with the stated cost.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/ShiftedAdjacentPairs.lean#L9-L27

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_13.hex_79.Def_LX_AffineLift
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_6b.hex_1c.Def_LX_StrictBandInversionCapacity

namespace Int
end Int
namespace LX
end LX
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace List
end List

namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
open LX
open LX.Core
open LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ} [NeZero n]

theorem LX.Core.FiniteCuts.shifted_adjacent_reverse_coordinate {p : State n} {c : ℤ} {d : Fin n → ℤ}
    (hd : AffineLift.IsLift p c d) (h : ℤ)
    (hband : ∀ i, 0 ≤ d i+h ∧ d i+h < (n : ℤ))
    (hinv : Function.Involutive (shiftedLiftPermutation p c h))
    (a : Fin n) (ha : a.val+1=(shiftedLiftPermutation p c h a).val) :
    d (shiftedLiftPermutation p c h a)=(n : ℤ)-1-h := by sorry
