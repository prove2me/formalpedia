-- Prove2me | Theorems.hex_ba.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_mem_A__82981b02288a
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_mem_A__82981b02288a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:31.406053+00:00
-- url     : https://prove2.me/theorems/baac9490-79e5-53b8-b778-90a23ef8ed00
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Phi Powers  A mem A  82981b02288a: P2 M Formalism Main Notions Unused Slot80 Phi Powers  A mem A  82981b02288a
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Phi Powers  A mem A  82981b02288a construction uses the P2 M Formalism Main Notions Unused Slot80 Phi Powers  A mem A  82981b02288a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L134-L141

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_mem_A__82981b02288a {a : LetA O n} (ha : a ∈ W.AΔ) : W.φA a ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«PhiPowers».«φA_mem_AΔ» := P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_mem_A__82981b02288a
