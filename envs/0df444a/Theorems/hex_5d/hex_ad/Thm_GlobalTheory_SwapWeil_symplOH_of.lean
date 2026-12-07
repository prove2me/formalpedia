-- Prove2me | Theorems.hex_5d.hex_ad.Thm_GlobalTheory_SwapWeil_symplOH_of
-- name    : GlobalTheory.SwapWeil.symplOH_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:03:11.720543+00:00
-- url     : https://prove2.me/theorems/5dad2a05-1b4f-598c-b5e8-761de7807de6
-- title:
--   Swap Weil: sympl OH of
-- statement:
--   The Swap Weil construction uses the sympl OH of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumCompGroupSwappingSymplecticEquiv.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumCompGroupSwappingSymplecticEquiv.lean#L17-L19

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_fe.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumCompGroupSwappingSymplecticEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SwapWeil
variable {D : D7}

theorem GlobalTheory.SwapWeil.symplOH_of {A B C E : HSp D} (e : WO A B → WO C E) (h : ∀ x y, symplO C E (e x) (e y) = symplO A B x y)
    (x y : WO A B) : symplOH C E (e x) (e y) = symplOH A B x y := by sorry
