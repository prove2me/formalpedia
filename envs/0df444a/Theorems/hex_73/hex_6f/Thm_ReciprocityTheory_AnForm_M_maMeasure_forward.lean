-- Prove2me | Theorems.hex_73.hex_6f.Thm_ReciprocityTheory_AnForm_M_maMeasure_forward
-- name    : ReciprocityTheory.AnForm.M.maMeasure_forward
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T09:32:42.203804+00:00
-- url     : https://prove2.me/theorems/736f5120-c133-50f4-a060-911c9e363414
-- title:
--   M: ma Measure forward
-- statement:
--   The M construction uses the ma Measure forward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MaMeasureB.lean#L160-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MaMeasureB.lean#L160-L182

import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X]

theorem ReciprocityTheory.AnForm.M.maMeasure_forward (A : FinHolAtlas e X) (Φ : Fin e → LocPot X)
    (hΦ : ∀ i, IsPotential A (Φ i)) (hPsh : ∀ i, IsPsh A (Φ i)) {g : X → ℝ} (hg : Measurable g)
    (hgi : MIntegrable A Φ g) :
    Integrable g (maMeasure A Φ) ∧ mInt A Φ g = ∫ x, g x ∂maMeasure A Φ := by sorry
