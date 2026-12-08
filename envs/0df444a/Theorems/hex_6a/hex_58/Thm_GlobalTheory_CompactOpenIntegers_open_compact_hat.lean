-- Prove2me | Theorems.hex_6a.hex_58.Thm_GlobalTheory_CompactOpenIntegers_open_compact_hat
-- name    : GlobalTheory.CompactOpenIntegers.open_compact_hat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:23:45.767314+00:00
-- url     : https://prove2.me/theorems/6a585c4a-ae59-5f06-bf34-380e1caed333
-- title:
--   Compact Open Integers: open compact hat
-- statement:
--   The Compact Open Integers construction uses the open compact hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L85-L96

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompactOpenIntegers.open_compact_hat :
    IsOpen {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ v.adicCompletionIntegers F} ∧
    IsCompact {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ v.adicCompletionIntegers F} := by sorry
