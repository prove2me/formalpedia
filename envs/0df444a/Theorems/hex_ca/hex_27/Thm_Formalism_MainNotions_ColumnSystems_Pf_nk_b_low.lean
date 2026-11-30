-- Prove2me | Theorems.hex_ca.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_b_low
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_b_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:33.697952+00:00
-- url     : https://prove2.me/theorems/ca27ed24-cb3e-5016-af07-cfc4d072b5fb
-- title:
--   Pf: nk b low
-- statement:
--   The Pf construction uses the nk b low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L19-L28

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_b_low (r y : ℕ) (hr : 1 ≤ r) : (y : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)⁻¹ ≤ (sdXi r y : ℝ) := by sorry
