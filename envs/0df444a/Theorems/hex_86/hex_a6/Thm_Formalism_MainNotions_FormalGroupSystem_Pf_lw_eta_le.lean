-- Prove2me | Theorems.hex_86.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_eta_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lw_eta_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:01.442591+00:00
-- url     : https://prove2.me/theorems/86a6093f-d2c1-4f33-9609-4e0d14c107dd
-- title:
--   Pf: lw eta le
-- statement:
--   The Pf construction uses the lw eta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L114-L122

import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lw_eta_le (hS : Formalism.MainNotions.SizesAt L) : 2 * L.etaSz ≤ L.sc.w'' D.R.n := by sorry
