-- Prove2me | Theorems.hex_7a.hex_69.Thm_GlobalTheory_T_heckeUl_eq_nebentypus_oldformTrace_sub_diag
-- name    : GlobalTheory.T.heckeUl_eq_nebentypus_oldformTrace_sub_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:29.265887+00:00
-- url     : https://prove2.me/theorems/7a69df49-8588-5152-bf42-5a66a810b8d8
-- title:
--   T: hecke Ul eq nebentypus oldform Trace sub diag
-- statement:
--   The T construction uses the hecke Ul eq nebentypus oldform Trace sub diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlEqNebentypusOldformTraceSubDiagStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlEqNebentypusOldformTraceSubDiagStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiag
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_ff.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiagStatement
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

theorem GlobalTheory.T.heckeUl_eq_nebentypus_oldformTrace_sub_diag : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (χ : DirichletCharacter ℂ N) (B : ℍ → ℂ), 0 < l → ChiInv k N N χ B → UlF k l B = χ (l : ZMod N) • (trOld k N l a b h (B ∣[k] toGL (dg l 1)) - B ∣[k] toGL (dg l 1)) := by sorry
