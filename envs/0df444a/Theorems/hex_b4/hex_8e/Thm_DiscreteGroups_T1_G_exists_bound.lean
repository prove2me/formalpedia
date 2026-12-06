-- Prove2me | Theorems.hex_b4.hex_8e.Thm_DiscreteGroups_T1_G_exists_bound
-- name    : DiscreteGroups.T1.G.exists_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:34:25.597486+00:00
-- url     : https://prove2.me/theorems/b48e703f-29a6-5d7b-bb8e-501b1520fcb6
-- title:
--   G: exists bound
-- statement:
--   The G construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L171-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L171-L197

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_CentralExponent_exists_bound
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_CuspRep_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H
variable (D : Dom E n 0)

theorem DiscreteGroups.T1.G.exists_bound (hn : 1 ≤ n) (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ F : L2 (latticeGL E n) (muG D),
      MemLp (Tf D u F) 2 D.ν ∧ eLpNorm (Tf D u F) 2 D.ν ≤ ENNReal.ofReal k * eLpNorm F 2 (quotMeasure (latticeGL E n) (muG D)) := by sorry
