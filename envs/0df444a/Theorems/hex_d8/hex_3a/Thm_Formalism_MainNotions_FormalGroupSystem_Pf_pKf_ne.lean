-- Prove2me | Theorems.hex_d8.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pKf_ne
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.pKf_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:21:57.106567+00:00
-- url     : https://prove2.me/theorems/d83a6c24-75cc-5899-9399-5f22c80157a2
-- title:
--   Pf: p Kf ne
-- statement:
--   The Pf construction uses the p Kf ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrimeCastNeZero.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PrimeCastNeZero.lean#L20-L26

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.pKf_ne (Y : Pend X) : ((p : ℕ) : X.G.Kf) ≠ 0 := by sorry
