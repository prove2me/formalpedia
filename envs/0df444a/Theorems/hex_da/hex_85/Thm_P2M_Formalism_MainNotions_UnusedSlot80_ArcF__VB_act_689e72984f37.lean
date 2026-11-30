-- Prove2me | Theorems.hex_da.hex_85.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_act_689e72984f37
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_act_689e72984f37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:18.414076+00:00
-- url     : https://prove2.me/theorems/da857269-03c5-541c-8f73-064ade96bb75
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc F  VB act 689e72984f37: P2 M Formalism Main Notions Unused Slot80 Arc F  VB act 689e72984f37
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc F  VB act 689e72984f37 construction uses the P2 M Formalism Main Notions Unused Slot80 Arc F  VB act 689e72984f37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L99-L104

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_act_689e72984f37 (T : LocLat G Qp LL O) (g : G) (x : T.V ⊗[Qp] B) :
    actVB PD T.ρ g (φVB PD (LL := LL) (V := T.V) x) = φVB PD (LL := LL) (V := T.V) (actVB PD T.ρ g x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcF».«φVB_act» := P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_act_689e72984f37
