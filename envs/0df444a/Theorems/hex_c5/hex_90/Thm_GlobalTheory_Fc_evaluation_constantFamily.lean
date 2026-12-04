-- Prove2me | Theorems.hex_c5.hex_90.Thm_GlobalTheory_Fc_evaluation_constantFamily
-- name    : GlobalTheory.Fc.evaluation_constantFamily
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:27:49.690667+00:00
-- url     : https://prove2.me/theorems/c590a676-fc8d-55eb-8b93-66c82d0701fa
-- title:
--   Fc: evaluation constant Family
-- statement:
--   The Fc construction uses the evaluation constant Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L382-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L382-L386

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}

theorem GlobalTheory.Fc.evaluation_constantFamily {α : Type} {R : α → ∀ D : D7, Obj D → Prop} (a : Par → α)
    (h : EvP fun κ K => ∀ β : BPt K, β.Is Q → R (a κ) β.D β.O) : Row0 Q (EvCC R) := by sorry
