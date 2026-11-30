-- Prove2me | Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:39:57.885201+00:00
-- url     : https://prove2.me/theorems/7fb71acb-c96e-5e72-bc4a-992c8ce0dfbe
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Phi Powers smul mem N  d009a2eea2f9: P2 M Formalism Main Notions Unused Slot80 Phi Powers smul mem N  d009a2eea2f9
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Phi Powers smul mem N  d009a2eea2f9 construction uses the P2 M Formalism Main Notions Unused Slot80 Phi Powers smul mem N  d009a2eea2f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L153-L159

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9 (T : LocLat G Qp LL O) {a : LetA O n} (ha : a ∈ W.AΔ) {z : W.DD T}
    (hz : z ∈ W.NΔ T) : a • z ∈ W.NΔ T := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«PhiPowers».«smul_mem_NΔ» := P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
