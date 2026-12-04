-- Prove2me | Theorems.hex_c1.hex_ba.Thm_CatalanHashing_Dynamic_ps_service_deletion
-- name    : CatalanHashing.Dynamic.ps_service_deletion
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:26:29.121156+00:00
-- url     : https://prove2.me/theorems/c1bac483-c983-5bee-a9a1-217cb05cd396
-- title:
--   Lemma B.5 — service deletion for the tagged processor-sharing population
-- statement:
--   Write $Q_{S,x}(k)$ for the probability that more than $k$ jobs are present at a uniformly sampled unit of service of $x$, averaged over independent uniform arrivals. For a finite circular queue with fixed positive job sizes and total work below one lap, the threshold form of the service-deletion identity is
--
--   $$Q_{S,x}(k+1)=\sum_{y\in S\setminus\{x\}}\frac{|y|}{m}Q_{S\setminus\{x\},y}(k).$$
--
--   The right side expresses time in the deleted system by summing the service each of its jobs receives while its population exceeds $k$.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, Appendix B, especially Lemmas B.5–B.6. https://arxiv.org/html/2611.05235v1#A2

import Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation

open MeasureTheory
open scoped Classical ENNReal

namespace CatalanHashing.Dynamic

/-- The tail form of the PS service-deletion identity (Lemma B.5). -/
theorem ps_service_deletion (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x) (room : (∑ x, len x) < m) (x : ι) (k : ℕ) :
    FairSojourn.meanServiceTail m len x (k+1) =
      ∑ y : {y : ι // y ≠ x}, ENNReal.ofReal ((len y.1 : ℝ) / m) *
        FairSojourn.meanServiceTail m (fun z : {z : ι // z ≠ x} => len z.1) y k := by sorry

end CatalanHashing.Dynamic
