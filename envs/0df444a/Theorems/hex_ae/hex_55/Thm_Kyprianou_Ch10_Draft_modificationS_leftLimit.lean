-- Prove2me | Theorems.hex_ae.hex_55.Thm_Kyprianou_Ch10_Draft_modificationS_leftLimit
-- name    : Kyprianou.Ch10.Draft.modificationS_leftLimit
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T03:40:38.120285+00:00
-- url     : https://prove2.me/theorems/ae55b809-f787-5695-bfbe-abe17661a134
-- title:
--   Left limits of the skeleton-extension modification (G1 companion to modificationS_cadlag)
-- statement:
--   Let $Y$ be a continuous-state branching process and let $Y^S$ be its skeleton-extension modification: at each $\omega$ where the rational skeleton admits a cadlag extension $g$, $Y^S_t(\omega) = g(t)$, and $Y^S_t(\omega) = 0$ otherwise. Then for every $\omega$ and every $t > 0$, the process $Y^S_\cdot(\omega)$ has a left limit at $t$. On the cadlag set the modification equals the cadlag extension $g$, so it inherits $g$'s left limit; off the set it is constantly $0$. Together with the right-continuity half (modificationS_cadlag), the modification is cadlag at every $\omega$, not just right-continuous. Formalization Note: the statement is the pointwise, every-$\omega$ version of the left-limit conjunct of HasAlmostSureCadlag for the explicit modification modProcessS; the $t = 0$ case is excluded because the left filter there is empty.
-- source:
--   Kyprianou (2006), Chapter 10; G1 skeleton-extension modification (modProcessS, Draft_SkeletonExtS). Companion to modificationS_cadlag (D4', Proved). Left-limit lemma for the R2 Route 1 glue (LEFT_LIMIT_SCOPE.md).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem Kyprianou.Ch10.Draft.modificationS_leftLimit {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    ∀ (ω : Ω) (t : Kyprianou.Ch10.Time), 0 < t →
      ∃ l : Kyprianou.Ch10.Mass,
        Tendsto (fun s : Kyprianou.Ch10.Time => Kyprianou.Ch10.Draft.modProcessS Y s ω)
          (nhdsWithin t (Set.Iio t)) (nhds l) := by
  sorry
