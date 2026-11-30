-- Prove2me | Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:06.159136+00:00
-- url     : https://prove2.me/theorems/8bab98e8-9038-5b36-b6ca-16dda6301837
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 In N i of ed612b93d57c: P2 M Formalism Main Notions Unused Slot80 Relay2 In N i of ed612b93d57c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 In N i of ed612b93d57c construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 In N i of ed612b93d57c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L76-L78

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c (T : LocLat G Qp LL O) (c : ZMod n) {x : W.DD T} (hx : x ∈ W.NΔ T)
    (hc : (letE c : LetA O n) • x = x) : Formalism.MainNotions.LiftingTheory.InNΔi W T c x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«InNΔi_of» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
