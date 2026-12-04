-- Prove2me | Theorems.hex_75.hex_07.Thm_CatalanHashing_Dynamic_fsch_clock_correct
-- name    : CatalanHashing.Dynamic.fsch_clock_correct
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:54:27.35033+00:00
-- url     : https://prove2.me/theorems/7507da36-f8f8-5b2f-bd89-8edc8f3c501f
-- title:
--   Correctness of the FSCH virtual service clock
-- statement:
--   Start the finite processor-sharing event scheduler at the canonical FSCH cut. Its departures satisfy the processor-sharing service equations. The algorithm lists each label exactly once, and its finish tag equals cumulative per-job service at its physical departure. Ties in arrivals and departures are allowed.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Sections 7.3–7.4 and Appendix B. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation
import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine
import Definitions.hex_3f.hex_38.Def_CatalanHashing_Dynamic_PSService

open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace CatalanHashing.Dynamic

theorem fsch_clock_correct (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (len : ι → ℕ) (hlen : ∀ i, 0 < len i) (h : ι → unitInterval) :
    let cut := FairSojourn.lapStart m len (fun i => canonical m (h i))
    let a := fun i => FairSojourn.arrival cut (h i)
    let d := ProcessorSharingLine.lineDepartures (fun i => (len i : ℝ)) a
    let tags := FairSojourn.finishTags m len h
    PSService.Valid (fun i => (len i : ℝ)) a d ∧
      (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList ∧
      ∀ p ∈ tags, p.2 = PSService.wallClock a d (d p.1) := by sorry

end CatalanHashing.Dynamic
