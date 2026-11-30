-- Prove2me | Theorems.hex_b2.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Aw_mem
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_Aw_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:01.972271+00:00
-- url     : https://prove2.me/theorems/b2726d15-f701-594a-b678-2d03ea6d9b8d
-- title:
--   Pf: th Aw mem
-- statement:
--   The Pf construction uses the th Aw mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThLinKConst.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThLinKConst.lean#L23-L23

import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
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
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} (K' : Type) [Field K'] [Algebra (K0 p) K']
variable {K'} (vp : K')

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_Aw_mem (w : WW p) (k : ℕ) : Aw K' w k ∈ Rp p K' vp := by sorry
