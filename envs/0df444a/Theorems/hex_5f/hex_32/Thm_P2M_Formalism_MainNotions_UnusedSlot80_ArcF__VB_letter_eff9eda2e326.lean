-- Prove2me | Theorems.hex_5f.hex_32.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:29.615545+00:00
-- url     : https://prove2.me/theorems/5f3213ac-7cf4-50ce-9965-b4b13c184e6d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc F  VB letter eff9eda2e326: P2 M Formalism Main Notions Unused Slot80 Arc F  VB letter eff9eda2e326
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc F  VB letter eff9eda2e326 construction uses the P2 M Formalism Main Notions Unused Slot80 Arc F  VB letter eff9eda2e326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L114-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L114-L125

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326 (T : LocLat G Qp LL O) (i : ZMod n) {x : T.V ⊗[Qp] B}
    (hx : x ∈ DcrisL PD T.ρ (W.emb i)) :
    φVB PD (LL := LL) (V := T.V) x ∈ DcrisL PD T.ρ (W.emb (i + 1)) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcF».«φVB_letter» := P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326
