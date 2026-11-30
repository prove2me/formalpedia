-- Prove2me | Theorems.hex_9d.hex_19.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___Ps_1c23e3604ce8
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2___Ps_1c23e3604ce8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:44.971443+00:00
-- url     : https://prove2.me/theorems/9d190a66-56f0-57c2-a371-f3e8f92d2696
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2   Ps 1c23e3604ce8: P2 M Formalism Main Notions Unused Slot80 Relay2   Ps 1c23e3604ce8
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2   Ps 1c23e3604ce8 construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2   Ps 1c23e3604ce8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1173-L1180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1173-L1180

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2___Ps_1c23e3604ce8 (j : ℕ) {Λ : LetA O n} (h : Λ ∈ Formalism.MainNotions.ArcLiftingSetup.Ps W) : (W.φA ^ j) Λ ∈ Formalism.MainNotions.ArcLiftingSetup.Ps W := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«φ_Ps» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2___Ps_1c23e3604ce8
