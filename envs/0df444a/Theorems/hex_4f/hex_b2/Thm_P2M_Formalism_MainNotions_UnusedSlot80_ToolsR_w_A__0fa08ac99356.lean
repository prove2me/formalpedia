-- Prove2me | Theorems.hex_4f.hex_b2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:46.999384+00:00
-- url     : https://prove2.me/theorems/4fb2a070-e219-5345-9b0c-e61dff5f0441
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Tools R w A  0fa08ac99356: P2 M Formalism Main Notions Unused Slot80 Tools R w A  0fa08ac99356
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Tools R w A  0fa08ac99356 construction uses the P2 M Formalism Main Notions Unused Slot80 Tools R w A  0fa08ac99356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L209-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmasUnramifiedOfRingCondition.lean#L209-L217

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356 (hR : RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) {w : (LetA O n)ˣ}
    (hw : W.φA W.π₀ = (w : LetA O n) * W.π₀ * qP W ^ (PD.p - 1)) : (w : LetA O n) ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ToolsR».«w_AΔ» := P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_w_A__0fa08ac99356
