-- Prove2me | Theorems.hex_d8.hex_a4.Thm_GlobalTheory_FockFamily_isUnit_of_injective_clm
-- name    : GlobalTheory.FockFamily.isUnit_of_injective_clm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:23.667488+00:00
-- url     : https://prove2.me/theorems/d8a49d73-1954-5998-aad1-1c445106caae
-- title:
--   Fock Family: is Unit of injective clm
-- statement:
--   The Fock Family construction uses the is Unit of injective clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolut.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsUnitUpperRightBlockOfHeisenbergDerivativeSolut.lean#L12-L17

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitUpperRightBlockOfHeisenbergDerivativeSolut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FockFamily
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.FockFamily.isUnit_of_injective_clm (B : V →L[ℝ] V) (h : Function.Injective B) : IsUnit B := by sorry
