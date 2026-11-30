-- Prove2me | Theorems.hex_97.hex_70.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC__D_Nl_0ab2085c1946
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcC__D_Nl_0ab2085c1946
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:09.784669+00:00
-- url     : https://prove2.me/theorems/9770f0ec-3b9f-51bf-9a7e-09c0aeb3719b
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc C  D Nl 0ab2085c1946: P2 M Formalism Main Notions Unused Slot80 Arc C  D Nl 0ab2085c1946
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc C  D Nl 0ab2085c1946 construction uses the P2 M Formalism Main Notions Unused Slot80 Arc C  D Nl 0ab2085c1946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L443-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L443-L448

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open TensorProduct

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcC__D_Nl_0ab2085c1946 (T : LocLat G Qp LL O) (c : ZMod n) (δ : W.Gam) {x : W.DD T} (hx : x ∈ W.Nl T c) :
    W.γD T δ x ∈ W.Nl T c := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcC».«γD_Nl» := P2M_Formalism_MainNotions_UnusedSlot80_ArcC__D_Nl_0ab2085c1946
