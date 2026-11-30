-- Prove2me | Theorems.hex_cd.hex_d7.Thm_Formalism_MainNotions_KernelEntryData_geV_neg
-- name    : Formalism.MainNotions.KernelEntryData.geV_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:13:46.253275+00:00
-- url     : https://prove2.me/theorems/cdd76202-4cc9-5276-95da-5174602a6f30
-- title:
--   Kernel Entry Data: ge V neg
-- statement:
--   The Kernel Entry Data construction uses the ge V neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementFormalValuationAllFields.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementFormalValuationAllFields.lean#L33-L35

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_6e.hex_cb.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFormalValuationAllFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)

theorem Formalism.MainNotions.KernelEntryData.geV_neg {x : Kc} {g : ℝ} (h : geV p Oc x g) : geV p Oc (-x) g := by sorry
