-- Prove2me | Theorems.hex_7d.hex_b2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_act_a922133db9c6
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_act_a922133db9c6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:11.37425+00:00
-- url     : https://prove2.me/theorems/7db2d284-5c10-5b67-8405-98df64b86f5b
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev R  V act a922133db9c6: P2 M Formalism Main Notions Unused Slot80 Lev R  V act a922133db9c6
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev R  V act a922133db9c6 construction uses the P2 M Formalism Main Notions Unused Slot80 Lev R  V act a922133db9c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L131-L136

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_act_a922133db9c6 (g : G) (y : V ⊗[Qp] B) :
    ιV PD (LL := LL) (V := V) (actVB PD ρ g y) = actVdR PD ρ g (ιV PD (LL := LL) (V := V) y) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevR».«ιV_act» := P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_act_a922133db9c6
