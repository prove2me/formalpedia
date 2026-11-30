-- Prove2me | Theorems.hex_bf.hex_2b.Thm_GlobalTheory_SignedHC_gapGt_iff
-- name    : GlobalTheory.SignedHC.gapGt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:12.997124+00:00
-- url     : https://prove2.me/theorems/bf2be9fa-1181-5c5a-8dfe-faa3faa865ea
-- title:
--   Signed HC: gap Gt iff
-- statement:
--   The Signed HC construction uses the gap Gt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L461-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L461-L466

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

theorem GlobalTheory.SignedHC.gapGt_iff {p q : ℕ} (lam : Ix p q → ℚ) (h : ℚ) : GapGt lam (h : ℝ) ↔ (h : WithTop ℚ) < ncGap (ofIx lam) := by sorry
