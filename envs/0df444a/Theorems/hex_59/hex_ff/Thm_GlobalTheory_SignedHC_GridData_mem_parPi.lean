-- Prove2me | Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
-- name    : GlobalTheory.SignedHC.GridData.mem_parPi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:49:10.169051+00:00
-- url     : https://prove2.me/theorems/59ffcbda-349c-5955-962d-2c060d1727cd
-- title:
--   Grid Data: mem par Pi
-- statement:
--   The Grid Data construction uses the mem par Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L877-L882
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L877-L882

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

theorem GlobalTheory.SignedHC.GridData.mem_parPi {i : ℕ} {x : ℚ × Bool} : x ∈ G.parPi i ↔
    (∃ l, l ≤ G.m ∧ x = (G.a l, decide (G.m - i ≤ l ∨ Even (G.m - i - l)))) ∨
    (x.1 ∈ G.cloudHalf ∧ x.2 = true) ∨
    (∃ l, G.m - i + 1 ≤ l ∧ l ≤ G.m ∧ x.1 ∈ G.blockC' l ∧ x.2 = true) := by sorry
