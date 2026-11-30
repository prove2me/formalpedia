-- Prove2me | Theorems.hex_d3.hex_be.Thm_GlobalTheory_SignedHC_lt_ncGap_iff
-- name    : GlobalTheory.SignedHC.lt_ncGap_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:55.789757+00:00
-- url     : https://prove2.me/theorems/d3be0d1b-1d00-5671-ac4e-9815a4e8a039
-- title:
--   Signed HC: lt nc Gap iff
-- statement:
--   The Signed HC construction uses the lt nc Gap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L258-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L258-L269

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

theorem GlobalTheory.SignedHC.lt_ncGap_iff {S : SPar} {h : ℚ} :
    (h : WithTop ℚ) < ncGap S ↔ ∀ x ∈ S, ∀ y ∈ S, x.2 ≠ y.2 → h < |x.1 - y.1| := by sorry
