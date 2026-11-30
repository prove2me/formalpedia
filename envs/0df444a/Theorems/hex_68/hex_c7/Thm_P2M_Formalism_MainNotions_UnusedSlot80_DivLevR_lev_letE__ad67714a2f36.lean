-- Prove2me | Theorems.hex_68.hex_c7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_letE__ad67714a2f36
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_letE__ad67714a2f36
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:53.479347+00:00
-- url     : https://prove2.me/theorems/68c7f25b-a618-5800-99fc-f0b6379a6c57
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Div Lev R lev let E  ad67714a2f36: P2 M Formalism Main Notions Unused Slot80 Div Lev R lev let E  ad67714a2f36
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Div Lev R lev let E  ad67714a2f36 construction uses the P2 M Formalism Main Notions Unused Slot80 Div Lev R lev let E  ad67714a2f36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevLetEMul.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevLetEMul.lean#L33-L36

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.DivLevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_letE__ad67714a2f36 (a : ZMod n) (ζ : LL) : W.lev a ζ (letE a : LetA O n) = 1 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«DivLevR».«lev_letE'» := P2M_Formalism_MainNotions_UnusedSlot80_DivLevR_lev_letE__ad67714a2f36
