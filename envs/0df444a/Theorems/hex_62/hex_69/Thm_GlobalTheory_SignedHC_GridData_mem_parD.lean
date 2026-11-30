-- Prove2me | Theorems.hex_62.hex_69.Thm_GlobalTheory_SignedHC_GridData_mem_parD
-- name    : GlobalTheory.SignedHC.GridData.mem_parD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:39:24.006844+00:00
-- url     : https://prove2.me/theorems/626937f6-9f67-4290-8a82-8508f6fab37a
-- title:
--   Grid Data: mem par D
-- statement:
--   The Grid Data construction uses the mem par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L869-L875
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L869-L875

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

theorem GlobalTheory.SignedHC.GridData.mem_parD {i j : ℕ} {x : ℚ × Bool} : x ∈ G.parD i j ↔
    (x.1 ∈ G.cloud ∧ x.2 = true) ∨
    (∃ l, 1 ≤ l ∧ l ≤ G.m ∧ x = (-(G.b l : ℚ), decide (l ≤ j + 1 ∨ Even (l - j - 1)))) ∨
    (∃ l, 1 ≤ l ∧ l ≤ j ∧ x.1 ∈ G.blockM l ∧ x.2 = true) ∨
    (∃ l, G.m - i + 1 ≤ l ∧ l ≤ G.m ∧ x.1 ∈ G.blockC l ∧ x.2 = true) := by sorry
