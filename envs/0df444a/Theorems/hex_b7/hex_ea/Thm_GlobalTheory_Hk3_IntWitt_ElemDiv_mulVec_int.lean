-- Prove2me | Theorems.hex_b7.hex_ea.Thm_GlobalTheory_Hk3_IntWitt_ElemDiv_mulVec_int
-- name    : GlobalTheory.Hk3.IntWitt.ElemDiv.mulVec_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:44.998485+00:00
-- url     : https://prove2.me/theorems/b7eaac54-a25a-5886-a7e5-2b5c54d08268
-- title:
--   Elem Div: mul Vec int
-- statement:
--   The Elem Div construction uses the mul Vec int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsElementaryDivisorsIntegralPreimageLattice.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsElementaryDivisorsIntegralPreimageLattice.lean#L14-L17

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Definitions.hex_e2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt GlobalTheory.Hk3.IntWitt.ElemDiv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWitt.ElemDiv.mulVec_int {m k : ℕ} {A : Matrix (Fin m) (Fin k) L} (hA : ∀ i j, A i j ∈ Formalism.UG.intL L)
    {c : Fin k → L} (hc : ∀ j, c j ∈ Formalism.UG.intL L) : ∀ i, (A *ᵥ c) i ∈ Formalism.UG.intL L := by sorry
