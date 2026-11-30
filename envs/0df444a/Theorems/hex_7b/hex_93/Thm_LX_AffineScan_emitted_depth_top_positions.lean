-- Prove2me | Theorems.hex_7b.hex_93.Thm_LX_AffineScan_emitted_depth_top_positions
-- name    : LX.AffineScan.emitted_depth_top_positions
-- status  : Proved
-- author  : @chaos-ghost
-- created : 2026-11-02T19:05:55.623201+00:00
-- url     : https://prove2.me/theorems/7b932aa4-a16d-4406-93fc-173b131bbc69
-- title:
--   Positions of top emitted depths
-- statement:
--   Write $I_n=\{0,\ldots,n-1\}$, with cyclic arithmetic modulo $n$ and integer representatives for inequalities; $[x]_n$ denotes the least nonnegative residue when $n>0$. For an integer board $d:I_n\to\mathbb Z$, put $F_i=i+d_i$, $\lambda_i=F_i\bmod n$, $C_{ij}=-\lfloor(((j-i)\bmod n)+d_j-d_i)/n\rfloor$, $B_i=\sum_j\max(-C_{ij},0)$, and $I(d)=\sum_{i<j}|\lfloor(F_j-F_i)/n\rfloor|$. Write $K_d(k)=|\{i:B_i\ge k\}|$. Let $Q$ compare the head targets into increasing order, let $U(d)=A(Q(d))$ be one comparison followed by rotation, and let $U^t$ denote $t$ sweeps. Let $h,M,K\in\mathbb N$, $h\ge2$, $B_i\le h$, $B_0<h$, $B_i=h\Rightarrow i\le M$, and $K_d(h-1)\le K$. At a first-lap position $0<j<n$, let $e_j$ be the depth emitted after comparing the prefix carrier with target $F_j$. Then
--
--   $$
--   e_j\le h-1,\qquad e_j=h-1\Rightarrow j\le\max(M,K).
--   $$
--
--   This is the local crowding estimate behind the scan deadline bound.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/CrowdedDeadline.lean#L25-L60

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
import Definitions.hex_af.hex_12.Def_LX_BackwardDepth
import Definitions.hex_34.hex_47.Def_LX_DepthCrowding
import Definitions.hex_8f.hex_60.Def_LX_FirstLapFormula

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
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
namespace LX.ForwardCarrier
end LX.ForwardCarrier
namespace List
end List

namespace LX.AffineScan
end LX.AffineScan
open LX
open LX.AffineScan
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem LX.AffineScan.emitted_depth_top_positions (d : Fin n → ℤ) (h M K : ℕ)
    (hpos : 2 ≤ h) (hmax : ∀ i, backwardDepth d i ≤ h)
    (hhead : backwardDepth d 0 < h)
    (hpositions : ∀ i, backwardDepth d i=h → i.val ≤ M)
    (hcount : depthCount d (h-1) ≤ K)
    (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    emittedDepth d j ≤ h-1 ∧
      (emittedDepth d j=h-1 → j ≤ max M K) := by sorry
