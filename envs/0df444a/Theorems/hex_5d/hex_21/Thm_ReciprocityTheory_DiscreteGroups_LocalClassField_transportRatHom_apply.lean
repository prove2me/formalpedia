-- Prove2me | Theorems.hex_5d.hex_21.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_transportRatHom_apply
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.transportRatHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:15:19.17446+00:00
-- url     : https://prove2.me/theorems/5d2166e0-874e-46ca-8f1c-c64a2e508a90
-- title:
--   Local Class Field: transport Rat Hom apply
-- statement:
--   The Local Class Field construction uses the transport Rat Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportA.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportA.lean#L108-L109

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_05.hex_41.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
  (p : ℕ) [Fact p.Prime]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.transportRatHom_apply (x : WithVal (Rat.padicValuation p)) :
    transportRatHom p K x = ((WithVal.equiv (Rat.padicValuation p) x : ℚ) : K) := by sorry
