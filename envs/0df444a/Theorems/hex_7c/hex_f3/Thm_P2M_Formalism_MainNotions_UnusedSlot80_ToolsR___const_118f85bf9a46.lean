-- Prove2me | Theorems.hex_7c.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___const_118f85bf9a46
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___const_118f85bf9a46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:43.441865+00:00
-- url     : https://prove2.me/theorems/7cf344ee-ff9b-54ff-bc5f-ba9f0147483f
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Tools R   const 118f85bf9a46: P2 M Formalism Main Notions Unused Slot80 Tools R   const 118f85bf9a46
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Tools R   const 118f85bf9a46 construction uses the P2 M Formalism Main Notions Unused Slot80 Tools R   const 118f85bf9a46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L258-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L258-L260

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
open Formalism.MainNotions.WachCoordinates
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___const_118f85bf9a46 (c : PowerSeries O) : W.φA (fun _ => c) = fun _ => W.φ₀ c := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ToolsR».«φ_const» := P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___const_118f85bf9a46
