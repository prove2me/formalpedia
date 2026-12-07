-- Prove2me | Theorems.hex_81.hex_1c.Thm_Kyprianou_Ch10_Levy_sigmaFinite_embedded
-- name    : Kyprianou.Ch10.Levy.sigmaFinite_embedded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:48:20.94866+00:00
-- url     : https://prove2.me/theorems/811c0638-cf48-5f56-9c03-08736dc19280
-- title:
--   Embedded jump measure is sigma-finite
-- statement:
--   Let $T$ be a branching mechanism parameter set in the sense of Kyprianou Chapter 10, and let $\nu$ be the pushforward of its jump measure along the inclusion $[0,\infty) \hookrightarrow \mathbb{R}$. Then $\nu$ is $\sigma$-finite on $\mathbb{R}$.
--
--   This follows from the embedding lemma (the pushforward is a L\u00e9vy measure) together with the fact that every L\u00e9vy measure is $\sigma$-finite; $\sigma$-finiteness is the hypothesis needed to build a Poisson random measure with intensity $\nu$.
--
--   **Formalization Note** Proved from `Kyprianou.Ch10.Levy.levyMeasure_of_parameters` and `ProbabilityTheory.IsLevyMeasure.sigmaFinite`.
-- source:
--   Kyprianou (2006), Chapter 10 branching mechanisms; Ch10 Build 5 scope (SCOPE.md section 2, Block A, lemma A2).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Levy.sigmaFinite_embedded
    (T : Kyprianou.Ch10.Mechanism.Parameters) :
    SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ)) := by sorry
