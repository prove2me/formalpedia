-- Prove2me | Theorems.hex_68.hex_1c.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:51.660751+00:00
-- url     : https://prove2.me/theorems/681cd562-c7ad-47a7-82b3-46b38a6936dc
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br tot d  753441a3469d: P2 M Formalism Main Notions Wach Coordinates Br tot d  753441a3469d
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br tot d  753441a3469d construction uses the P2 M Formalism Main Notions Wach Coordinates Br tot d  753441a3469d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L270-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L270-L274

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {W}
variable (W)
attribute [instance] Coord.acg Coord.mod
variable {W}
variable {I : BaseId W} {T : LocLat G Qp LL O}
variable [NeZero n]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d (C : Coord W I T) (z : ZMod n → C.V) :
    tot C ((latOf C).dφ z) = W.φD T (tot C z) - tot C z := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«tot_dφ» := P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d
