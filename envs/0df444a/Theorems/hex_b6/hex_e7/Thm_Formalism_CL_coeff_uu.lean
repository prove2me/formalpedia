-- Prove2me | Theorems.hex_b6.hex_e7.Thm_Formalism_CL_coeff_uu
-- name    : Formalism.CL.coeff_uu
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:11:55.593219+00:00
-- url     : https://prove2.me/theorems/b6e7fe05-585a-53e3-9cce-d13f1a861198
-- title:
--   CL: coeff uu
-- statement:
--   The CL construction uses the coeff uu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L49-L51

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.coeff_uu (g j : ℕ) :
    PowerSeries.coeff j (uu p g) = (p : ℚ_[p])⁻¹ * (phiIter p g).coeff j := by sorry
