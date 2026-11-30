-- Prove2me | Theorems.hex_c6.hex_cb.Thm_GlobalTheory_SignedHC_GridData_mem_lam
-- name    : GlobalTheory.SignedHC.GridData.mem_lam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:31:33.407048+00:00
-- url     : https://prove2.me/theorems/c6cb684c-ba8c-414a-b306-d9cc75106e1e
-- title:
--   Grid Data: mem lam
-- statement:
--   The Grid Data construction uses the mem lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L861-L863
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L861-L863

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

theorem GlobalTheory.SignedHC.GridData.mem_lam {x : ℚ × Bool} : x ∈ G.lam ↔
    (∃ i, i ≤ G.m ∧ x = (G.a i, decide (Even (G.m - i)))) ∨ (x.1 ∈ G.cloudHalf ∧ x.2 = true) := by sorry
