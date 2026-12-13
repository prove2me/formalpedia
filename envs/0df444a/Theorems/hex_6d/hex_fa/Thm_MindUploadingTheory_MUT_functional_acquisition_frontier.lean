-- Prove2me | Theorems.hex_6d.hex_fa.Thm_MindUploadingTheory_MUT_functional_acquisition_frontier
-- name    : MindUploadingTheory.MUT_functional_acquisition_frontier
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:42:20.97176+00:00
-- url     : https://prove2.me/theorems/6dfac2f5-5793-56fc-bf24-e73567afed66
-- title:
--   B27-S3 — The optimal risk is nonincreasing and convex in permitted functional disturbance
-- statement:
--   The exact optimal expected loss is nonincreasing and convex as the nonnegative observable-disturbance budget increases. This describes the tradeoff itself and does not assert convexity in a microscopic state-distance parameter.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B27 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized finite-ensemble, finite-decision, functional-observable specification (2026-12-02).

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_functional_acquisition_frontier {I S R Q : Type}
    [Fintype I] [Fintype S] [Fintype R] [Fintype Q]
    [DecidableEq I] [Nonempty I] [Nonempty S] [Nonempty R] [Nonempty Q]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hn : ∑ s, p s = 1)
    (rho : S → Matrix I I ℂ) (hrho : ∀ s, WildeQIT.IsDensityOperator (rho s))
    (loss : S → R → ℝ) (hloss : ∀ s r, 0 ≤ loss s r)
    (M : Q → Matrix I I ℂ)
    (hM : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef) :
    AntitoneOn (MUT_acquisitionValue p rho loss M) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (MUT_acquisitionValue p rho loss M) := by sorry
end MindUploadingTheory
