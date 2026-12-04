-- Prove2me | Theorems.hex_b0.hex_0b.Thm_GlobalTheory_VDiv_VarpiDivModule_onLie_eq
-- name    : GlobalTheory.VDiv.VarpiDivModule.onLie_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:31:58.666013+00:00
-- url     : https://prove2.me/theorems/b00b344d-e1ca-5ec1-8b63-d818d4fc2929
-- title:
--   Varpi Div Module: on Lie eq
-- statement:
--   The Varpi Div Module construction uses the on Lie eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L28-L30

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}

theorem GlobalTheory.VDiv.VarpiDivModule.onLie_eq (H : VarpiDivModule p O S) (a : O) :
    H.ι.onLie a = algebraMap O S a • LinearMap.id := by sorry
