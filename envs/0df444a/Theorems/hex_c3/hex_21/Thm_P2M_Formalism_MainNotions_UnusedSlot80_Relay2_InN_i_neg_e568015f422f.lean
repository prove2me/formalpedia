-- Prove2me | Theorems.hex_c3.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_neg_e568015f422f
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_neg_e568015f422f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:15.029383+00:00
-- url     : https://prove2.me/theorems/c3217f51-ebca-54a5-8ea6-ce212514b7f9
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 In N i neg e568015f422f: P2 M Formalism Main Notions Unused Slot80 Relay2 In N i neg e568015f422f
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 In N i neg e568015f422f construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 In N i neg e568015f422f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L62-L65

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_neg_e568015f422f (T : LocLat G Qp LL O) (c : ZMod n) {x : W.DD T}
    (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T c x) : Formalism.MainNotions.LiftingTheory.InNΔi W T c (-x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«InNΔi_neg» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_neg_e568015f422f
