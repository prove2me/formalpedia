-- Prove2me | Theorems.hex_a3.hex_43.Thm_GlobalTheory_SignedHC_GridData_a_pred
-- name    : GlobalTheory.SignedHC.GridData.a_pred
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:34:42.141385+00:00
-- url     : https://prove2.me/theorems/a3431bb2-0092-53ed-ab5e-ed71da26442f
-- title:
--   Grid Data: a pred
-- statement:
--   The Grid Data construction uses the a pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L827-L829
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L827-L829

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)

theorem GlobalTheory.SignedHC.GridData.a_pred {i : ℕ} (hi : 1 ≤ i) : G.a (i - 1) = G.a i + G.ga := by sorry
