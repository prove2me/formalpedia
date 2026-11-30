-- Prove2me | Theorems.hex_54.hex_8a.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_N__b3c30dd050d7
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_tot_N__b3c30dd050d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:56.057064+00:00
-- url     : https://prove2.me/theorems/548adf67-8827-5202-a3d3-8d42f52f3325
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br tot N  b3c30dd050d7: P2 M Formalism Main Notions Wach Coordinates Br tot N  b3c30dd050d7
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br tot N  b3c30dd050d7 construction uses the P2 M Formalism Main Notions Wach Coordinates Br tot N  b3c30dd050d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L154-L156

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_tot_N__b3c30dd050d7 (C : Coord W I T) (x : ZMod n → C.V) (hx : ∀ i, x i ∈ (latOf C).N i) :
    tot C x ∈ W.NΔ T := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«tot_NΔ» := P2M_Formalism_MainNotions_WachCoordinates_Br_tot_N__b3c30dd050d7
