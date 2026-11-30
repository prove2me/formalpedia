-- Prove2me | Theorems.hex_6e.hex_d0.Thm_GlobalTheory_SignedHC_GridData_ofHCParam_spec
-- name    : GlobalTheory.SignedHC.GridData.ofHCParam_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:35:15.668053+00:00
-- url     : https://prove2.me/theorems/6ed061ce-c422-496a-9015-cd676aba9e4c
-- title:
--   Grid Data: of HCParam spec
-- statement:
--   The Grid Data construction uses the of HCParam spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1006-L1010
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1006-L1010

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
variable {G}
variable (G)
variable {G}
variable (G)

theorem GlobalTheory.SignedHC.GridData.ofHCParam_spec {R : Ranks} (P : HCParam R) (s ga : ℕ) (cen : ℕ → ℤ) :
    (∀ i, P.v i = (ofHCParam P s ga cen).v (i.1 + 2)) ∧ (∀ l, P.b l = (ofHCParam P s ga cen).b (l.1 + 1)) ∧
      ∀ l, P.e l = (ofHCParam P s ga cen).e (l.1 + 1) := by sorry
