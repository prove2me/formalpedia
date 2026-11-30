-- Prove2me | Theorems.hex_da.hex_d3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:52.635339+00:00
-- url     : https://prove2.me/theorems/dad3431b-805d-5ce4-823f-d0fe8db0948b
-- title:
--   P2 M Formalism Main Notions Unused Slot80 LG    X eq 5c7691e58842: P2 M Formalism Main Notions Unused Slot80 LG    X eq 5c7691e58842
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 LG    X eq 5c7691e58842 construction uses the P2 M Formalism Main Notions Unused Slot80 LG    X eq 5c7691e58842 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L414-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L414-L414

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842 : W.φ₀ X = (1 + X) ^ PD.p - 1 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LG».«φ₀_X_eq» := P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842
