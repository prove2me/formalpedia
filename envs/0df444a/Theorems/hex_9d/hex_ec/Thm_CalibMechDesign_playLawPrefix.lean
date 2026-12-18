-- Prove2me | Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
-- name    : CalibMechDesign.playLawPrefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:21:30.419351+00:00
-- url     : https://prove2.me/theorems/9dec5b62-0513-51a7-bbaf-475820fc2052
-- title:
--   Consistency of the finite-horizon laws of play
-- statement:
--   Let $P^t$ be the state-history law through $t$ rounds of a finite dynamic mechanism with valid behavioral strategies. If $d_t$ drops the last record and keeps the state, then
--   $$(d_t)_*P^{t+1}=P^t.$$
--
--   This gives the projective consistency needed to extend the finite-horizon play laws to an infinite history.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1, (C.1), p. 41; dynamic law in Appendix D.3.1.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem CalibMechDesign.playLawPrefix {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) :
    (playLaw ρ f a0 φ st (t+1)).map (fun x => (x.1, Fin.init x.2)) = playLaw ρ f a0 φ st t := by sorry
