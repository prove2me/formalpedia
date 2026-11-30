-- Prove2me | Theorems.hex_c6.hex_9b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC__pow_span_046b54d19f4d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcC__pow_span_046b54d19f4d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:14.351647+00:00
-- url     : https://prove2.me/theorems/c69b1333-4d1e-5e80-b789-064c0250db87
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc C  pow span 046b54d19f4d: P2 M Formalism Main Notions Unused Slot80 Arc C  pow span 046b54d19f4d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc C  pow span 046b54d19f4d construction uses the P2 M Formalism Main Notions Unused Slot80 Arc C  pow span 046b54d19f4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L267-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L267-L284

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcC__pow_span_046b54d19f4d (T : LocLat G Qp LL O) (S : Set (W.DD T)) (k : ℕ) (z : W.DD T)
    (hz : z ∈ Submodule.span (LetA O n) (W.φD T '' S)) :
    ((W.φD T) ^ k) z ∈ Submodule.span (LetA O n) (((W.φD T) ^ (k + 1)) '' S) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcC».«φpow_span» := P2M_Formalism_MainNotions_UnusedSlot80_ArcC__pow_span_046b54d19f4d
