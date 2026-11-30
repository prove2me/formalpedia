-- Prove2me | Theorems.hex_bf.hex_c8.Thm_GlobalTheory_Shin_IsoPart_orth_subrepresentation
-- name    : GlobalTheory.Shin.IsoPart.orth_subrepresentation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:21.6608+00:00
-- url     : https://prove2.me/theorems/bfc86a4d-4eaf-5a5f-9071-f8ecc68edb96
-- title:
--   Iso Part: orth subrepresentation
-- statement:
--   The Iso Part construction uses the orth subrepresentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L45-L81

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
open GlobalTheory.Shin.IsoPart

theorem GlobalTheory.Shin.IsoPart.orth_subrepresentation {G : Type} [Group G] [Finite G] {Y : G → ℂ} (hY : GlobalTheory.BI.IsChar ℂ ℂ Y)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (h : ∑ᶠ g, star (Y g) * LinearMap.trace ℂ V (ρ g) = 0) (A : Subrepresentation ρ) :
    ∑ᶠ g, star (Y g) * LinearMap.trace ℂ A.toSubmodule (A.toRepresentation g) = 0 := by sorry
