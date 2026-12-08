-- Prove2me | Theorems.hex_a4.hex_44.Thm_GlobalTheory_CompactOpenIntegers_cut_add
-- name    : GlobalTheory.CompactOpenIntegers.cut_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:24:31.641424+00:00
-- url     : https://prove2.me/theorems/a444f3b3-2b9b-590f-9e8a-859e3eb42dbf
-- title:
--   Compact Open Integers: cut add
-- statement:
--   The Compact Open Integers construction uses the cut add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L192-L193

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
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompactOpenIntegers.cut_add {e f : S} (h : e * f = 0) (M : Matrix n n S) : cut e M * cut f M = cut (e + f) M := by sorry
