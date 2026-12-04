-- Prove2me | Theorems.hex_53.hex_ef.Thm_GlobalTheory_LiftInt_intCast_le_one
-- name    : GlobalTheory.LiftInt.intCast_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:52.080685+00:00
-- url     : https://prove2.me/theorems/53efbfe7-fa4f-5ace-bfc5-3e7921de64f5
-- title:
--   Lift Int: int Cast le one
-- statement:
--   The Lift Int construction uses the int Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaximalCompactUnitaryOfSplitPlaceLift.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaximalCompactUnitaryOfSplitPlaceLift.lean#L70-L73

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactUnitaryOfSplitPlaceLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LiftInt
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.LiftInt.intCast_le_one (s : SplitPlace L) (m : ℤ) :
    Valued.v ((m : s.v.adicCompletion (maximalRealSubfield L))) ≤ 1 := by sorry
