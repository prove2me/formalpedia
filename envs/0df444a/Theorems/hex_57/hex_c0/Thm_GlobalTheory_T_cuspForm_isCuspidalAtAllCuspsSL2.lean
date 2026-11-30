-- Prove2me | Theorems.hex_57.hex_c0.Thm_GlobalTheory_T_cuspForm_isCuspidalAtAllCuspsSL2
-- name    : GlobalTheory.T.cuspForm_isCuspidalAtAllCuspsSL2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:43.50084+00:00
-- url     : https://prove2.me/theorems/57c099c5-f58f-5886-8a77-e645cde2b92b
-- title:
--   T: cusp Form is Cuspidal At All Cusps SL2
-- statement:
--   The T construction uses the cusp Form is Cuspidal At All Cusps SL2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormIsCuspidalAtAllCuspsSL2Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormIsCuspidalAtAllCuspsSL2Statement.lean#L7-L8

import Mathlib
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormIsCuspidalAtAllCuspsSL2
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormIsCuspidalAtAllCuspsSL2Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspForm_isCuspidalAtAllCuspsSL2 : ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (f : CuspForm Γ k), CuspAll k f := by sorry
