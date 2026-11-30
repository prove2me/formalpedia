-- Prove2me | Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:58:50.369627+00:00
-- url     : https://prove2.me/theorems/93ccbb58-54f6-49d3-bab7-3bc32dbc7022
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br Coord t   7391a3013198: P2 M Formalism Main Notions Wach Coordinates Br Coord t   7391a3013198
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br Coord t   7391a3013198 construction uses the P2 M Formalism Main Notions Wach Coordinates Br Coord t   7391a3013198 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L170-L171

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

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198 (C : Coord W I T) (i : ZMod n) (x : C.V) (δ : W.Gam) (hδ : δ ∈ W.DelF) :
    W.γD T δ (C.t i x) = C.t i x := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«Coord».«t_Δ» := P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
