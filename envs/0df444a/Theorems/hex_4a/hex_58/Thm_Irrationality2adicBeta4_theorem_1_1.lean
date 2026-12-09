-- Prove2me | Theorems.hex_4a.hex_58.Thm_Irrationality2adicBeta4_theorem_1_1
-- name    : Irrationality2adicBeta4.theorem_1_1
-- status  : Open
-- author  : @LG
-- created : 2026-12-08T23:16:45.837957+00:00
-- url     : https://prove2.me/theorems/4a58c03e-4073-53c2-aa93-2d027027f7b3
-- title:
--   Theorem 1.1 — β₂(4) exists, is irrational, and has 2-adic irrationality measure ≤ 20 log 2 / (8 log 2 − 5) < 25.4284
-- statement:
--   Theorem 1.1 of Anand: (i) the Kubota–Leopoldt 2-adic Dirichlet beta value $\beta_2(4)=\lim_{r\to\infty}\beta(4-2^r)$ exists in $\mathbb Q_2$; (ii) $\beta_2(4)$ is irrational ($\beta_2(4)\notin\mathbb Q$); (iii) its 2-adic irrationality measure satisfies $\mu(\beta_2(4))\le \frac{20\log 2}{8\log 2-5}<25.4284$.
-- source:
--   Prince Anand, Irrationality of the 2-adic Dirichlet beta value beta_2(4), Dec 2026, https://github.com/princeanand099/irrationality-2adic-beta4-lean4 (comparator/ChallengeDefs.lean, Challenge.lean) (comparator/Challenge.lean, Theorem 1.1)

import Mathlib
import Definitions.hex_31.hex_98.Def_Irrationality2adicBeta4_Defs
open Filter Topology

namespace Irrationality2adicBeta4
theorem theorem_1_1 :
    Filter.Tendsto beta2At4Seq Filter.atTop (nhds beta2At4) ∧
    (∀ r : ℚ, beta2At4 ≠ (r : ℚ_[2])) ∧
    twoAdicIrrationalityMeasure beta2At4 ≤
      ENNReal.ofReal (20 * Real.log 2 / (8 * Real.log 2 - 5)) ∧
    20 * Real.log 2 / (8 * Real.log 2 - 5) < 25.4284 := by sorry
end Irrationality2adicBeta4
