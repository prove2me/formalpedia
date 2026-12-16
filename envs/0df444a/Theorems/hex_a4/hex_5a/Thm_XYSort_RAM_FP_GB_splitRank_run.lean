-- Prove2me | Theorems.hex_a4.hex_5a.Thm_XYSort_RAM_FP_GB_splitRank_run
-- name    : XYSort.RAM.FP.GB.splitRank_run
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:39.402728+00:00
-- url     : https://prove2.me/theorems/a45ac3f6-1c41-582a-9189-e8eb4cf7f6fb
-- title:
--   Computing prefix Gram data for an independent pivot list
-- statement:
--   Let $J$ be an ordered set of independent pivot rows in a compiled integer matrix with $q$ columns and entries bounded in absolute value by $n^4$ on these rows. Assume the specified register layout, word capacity, dimension bounds and clear scratch space. The rank-dependent Gram program produces the exact determinant information and the stored pivot matrix, with the original forward map preserved. For $k=|J|$ the time bound is
--
--   $$
--   12+\begin{cases}0&k=0,\\ T_{\mathrm{direct}}(n,k,q)&k>0,\end{cases}
--   $$
--
--   where $T_{\mathrm{direct}}$ is the full operation count for the fixed arithmetic scheme. This supplies the integer data for the pivot change of coordinates, including the empty pivot case.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 9–12 and 21–22, Sections 5.2–5.4 and Appendix A.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 2200000 in
theorem splitRank_run (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (hn : 5000≤n) (cap : n^11<radix U n)
    (room : 0<J.card → InitSpace S K n q J.card (radix U n)) (hf : capFactor S K≤U.factor)
    (nb : S.n≤n) (hm : M≤n^2) (hc : matchingCount n≤n) (base : Base n s)
    (old : Compiled s tag P Q L) (out : PJ.Output s n J) (r34 : s.reg 34=M) (rq : s.reg 81=q)
    (small : ∀ i∈J, ∀ j, (PJ.Row P Q (Gap.OpMap.output L) i j).natAbs ≤ n^4)
    (ind : LinearIndependent ℝ (Gram.euclid (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl)))
    (blank : ∀ i, n^6≤ i → s.mem i=0)
    (clear : ∀ i, 300*n^5≤ i → i<301*n^5 → s.mem i=0) (word : s.mem (20*n^5+3)=M) :
    let W := fullWidth S K n q J.card
    let g := PJ.Row P Q (Gap.OpMap.output L)
    ∃ t≤splitTime S K n q J.card, ∃ z, Exec U X Y tape (splitRank S K) s t z ∧
      Request.AfterGram n W s z g J ∧ z.reg 125=fullDepth S K n q J.card ∧ DirectFrame n s z ∧
      Compiled z tag P Q L ∧ Target z n W g J := by sorry
end
end XYSort.RAM.FP.GB
