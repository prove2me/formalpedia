-- Prove2me | Theorems.hex_80.hex_7a.Thm_GroundTheory_PAdicHodge_TeichLift_exists_glue
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:57:38.423018+00:00
-- url     : https://prove2.me/theorems/807a5355-abc9-47ae-b6e1-b5481882afcf
-- title:
--   Teich Lift: exists glue
-- statement:
--   The Teich Lift construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L127-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L127-L294

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}

theorem GroundTheory.PAdicHodge.TeichLift.exists_glue (r : ℕ → Set.Ioo (0 : ℝ) 1) (hr : ∀ t, (r (t + 1) : ℝ) ≤ r t)
    (hr0 : Tendsto (fun t => (r t : ℝ)) atTop (𝓝 0)) (x : (t : ℕ) → ℕ → T.RobbaExt (r t))
    (hC : ∀ t, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀,
      T.extNorm (r t) (topRad (r t)) (x t J - x t K) ≤ ε ∧
      T.extNorm (r t) ⟨r (t + 1), (r (t + 1)).2.1, hr t⟩ (x t J - x t K) ≤ ε)
    (hD : ∀ t, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
      T.extNorm (r (t + 1)) (topRad (r (t + 1))) (T.res (hr t) (x t J) - x (t + 1) J) ≤ ε) :
    ∃ g : T.RobbaExt (r 0), ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
      T.extNorm (r 0) (topRad (r 0)) (g - x 0 J) ≤ ε ∧
      T.extNorm (r 0) ⟨r 1, (r 1).2.1, hr 0⟩ (g - x 0 J) ≤ ε := by sorry
