-- Prove2me | Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
-- name    : GlobalTheory.Fc.Row.map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:24:20.161917+00:00
-- url     : https://prove2.me/theorems/4dcc2d6a-aaa6-590f-9e0b-48917da8d830
-- title:
--   Row: map
-- statement:
--   The Row construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L337-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L337-L347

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
variable {Bd' : BdT} {Q' : V4.Slot} {Lk' : LkT Bd'} (π : ∀ D O c, Bd D O c → Bd' D O c)

theorem GlobalTheory.Fc.Row.map (hQ : ∀ K X f T c, Q K X f T c → Q' K X f T c)
    (hL : ∀ (K : Ctx) (β : BPt K) (c : ℝ) (b : Bd β.D β.O c), β.Is Q → Lk K β c b → Lk' K β c (π _ _ c b))
    {H : ∀ 𝒜 : FamClass, RawSel Bd' 𝒜 → Prop} (h : Row Q' Lk' H) : Row Q Lk fun 𝒜 σ => H 𝒜 (RawSel.map π σ) := by sorry
