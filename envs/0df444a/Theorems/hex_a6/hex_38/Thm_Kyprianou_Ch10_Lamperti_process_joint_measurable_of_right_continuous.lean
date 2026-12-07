-- Prove2me | Theorems.hex_a6.hex_38.Thm_Kyprianou_Ch10_Lamperti_process_joint_measurable_of_right_continuous
-- name    : Kyprianou.Ch10.Lamperti.process_joint_measurable_of_right_continuous
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T18:34:36.276669+00:00
-- url     : https://prove2.me/theorems/a638c885-b379-568c-8b42-ebc786b310e6
-- title:
--   Joint measurability of the CSBP coordinate process from pointwise right-continuity
-- statement:
--   If every path $s \mapsto Y_s(\omega)$ of a CSBP $Y$ is right-continuous and each coordinate $\omega \mapsto Y_s(\omega)$ is measurable (a field of `CSBPRaw`), then the coordinate process $(s, \omega) \mapsto Y_s(\omega)$ is jointly measurable on $\mathbb{R}_{\ge 0} \times \Omega$. Proved as the pointwise limit of right-sided rational inf-envelopes. This is the joint-measurability input for the occupation clock of the reverse Lamperti transform.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability sub-build M2 for the reverse direction (child c61fb091) and Theorem 10.14 clause 2, mission 18389c6b.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.process_joint_measurable_of_right_continuous :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
        Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
          (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω))) →
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) := by
  sorry
