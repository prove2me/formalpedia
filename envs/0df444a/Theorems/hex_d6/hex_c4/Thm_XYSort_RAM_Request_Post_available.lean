-- Prove2me | Theorems.hex_d6.hex_c4.Thm_XYSort_RAM_Request_Post_available
-- name    : XYSort.RAM.Request.Post.available
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:52:54.075607+00:00
-- url     : https://prove2.me/theorems/d6c43bd4-e2bd-5037-a8d0-c30181dbf02d
-- title:
--   Supplying sampled block entries at adaptive precision
-- statement:
--   Consider a supported block panel produced from the comparison forest, with at most $n^2$ rows, the specified precision limits and sufficient word and workspace capacity. In a block with minor-ratio bit bound $b$, the matrix request routine works for each precision guess $B$ in the range
--
--   $$
--   \ell(n)\le B\le 2b.
--   $$
--
--   It reports whether every sampled entry has magnitude at most $2^B$. On success it supplies the required signed dyadic encoding at the prescribed input precision, within the block cost allowance and with protected data unchanged. The same panel can serve all guesses used in the adaptive solve.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 10–13 and 19–22, Sections 5.3–5.5 and Appendix A. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
theorem Post.available (p : Post h z) (X Y : Fin n → ℝ)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (size : FP.WLS.Block.WidthOK n)
    (room : PCols.ratioRoom n H (radix U n))
    (width : ∀ q k : ℕ, q≤sourceLimit n → 0<k → k≤q →
      ((arena S H n q k).q:ℝ)≤(n:ℝ)^(51/100:ℝ)) :
    AllBlocks.Available U X Y (PCols.oracle H) q₀ J.card wid₀ D₀ y rowsPart.id live₀ z := by sorry
end
end XYSort.RAM.Request
