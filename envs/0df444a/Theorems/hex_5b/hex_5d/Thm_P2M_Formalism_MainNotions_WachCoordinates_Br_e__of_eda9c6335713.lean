-- Prove2me | Theorems.hex_5b.hex_5d.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_e__of_eda9c6335713
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_e__of_eda9c6335713
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:52.791958+00:00
-- url     : https://prove2.me/theorems/5b5dea59-c18d-5803-bcd1-862c931a3b79
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br e  of eda9c6335713: P2 M Formalism Main Notions Wach Coordinates Br e  of eda9c6335713
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br e  of eda9c6335713 construction uses the P2 M Formalism Main Notions Wach Coordinates Br e  of eda9c6335713 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RealExtOfExact.lean#L251-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RealExtOfExact.lean#L251-L264

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {I : BaseId W} {T Y : LocLat G Qp LL O}
variable {e : W.DD W.one} {ι : LatHom T.L Y.L} {π : LatHom Y.L W.one.L} {E : W.DD Y}
variable [NeZero n]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_e__of_eda9c6335713 (C₀ : Coord W I W.one) (e₀ : C₀.V) (he₀ : ∀ i, C₀.t i e₀ = (letE i : LetA O n) • e) :
    ∀ δ ∈ W.DelF, W.γD W.one δ e = e := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«eΔ_of» := P2M_Formalism_MainNotions_WachCoordinates_Br_e__of_eda9c6335713
