-- Prove2me | Theorems.hex_a3.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PlaceB_mono
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.PlaceB.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:59:31.101042+00:00
-- url     : https://prove2.me/theorems/a35af5d8-b567-4fa8-916c-ba59a1137d31
-- title:
--   Place B: mono
-- statement:
--   The Place B construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RamifiedLatticeOfChainEstimates.lean#L33-L39

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.PlaceB.mono {j : ℕ} {v : X.Pl} {i : ℕ} {g g' : ℝ} (h : g' ≤ g) (hP : PlaceB X Y j v i g) :
    PlaceB X Y j v i g' := by sorry
