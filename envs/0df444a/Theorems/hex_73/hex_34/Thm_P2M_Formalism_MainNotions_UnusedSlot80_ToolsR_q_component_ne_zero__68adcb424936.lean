-- Prove2me | Theorems.hex_73.hex_34.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:19.030503+00:00
-- url     : https://prove2.me/theorems/7334cb96-cbbf-5663-8748-fa2a1066b97d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Tools R q component ne zero  68adcb424936: P2 M Formalism Main Notions Unused Slot80 Tools R q component ne zero  68adcb424936
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Tools R q component ne zero  68adcb424936 construction uses the P2 M Formalism Main Notions Unused Slot80 Tools R q component ne zero  68adcb424936 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L175-L180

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936 (hR : RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) (i : ZMod n) : qP W i ≠ 0 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ToolsR».«q_component_ne_zero'» := P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936
