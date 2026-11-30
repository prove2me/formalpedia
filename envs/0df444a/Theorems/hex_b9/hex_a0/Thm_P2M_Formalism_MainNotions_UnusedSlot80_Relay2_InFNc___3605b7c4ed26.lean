-- Prove2me | Theorems.hex_b9.hex_a0.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:15.747636+00:00
-- url     : https://prove2.me/theorems/b9a0746b-0b79-5ebe-a150-ac4392c0618c
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 In FNc   3605b7c4ed26: P2 M Formalism Main Notions Unused Slot80 Relay2 In FNc   3605b7c4ed26
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 In FNc   3605b7c4ed26 construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 In FNc   3605b7c4ed26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1003-L1011
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1003-L1011

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26 (T : LocLat G Qp LL O) (hC : Ctx W T) (i : ZMod n) (r : ℕ) {x : W.DD T}
    (hx : Formalism.MainNotions.ArcLiftingSetup.InFNc W T i (W.π₀ ^ r) x) :
    Formalism.MainNotions.ArcLiftingSetup.InFNc W T i (W.π₀ ^ r) (W.γ T x - x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«InFNc_γ» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26
