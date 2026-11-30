-- Prove2me | Theorems.hex_91.hex_27.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__fixed_6994897e7880
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_tr__fixed_6994897e7880
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:55.673901+00:00
-- url     : https://prove2.me/theorems/91277a7a-9f4f-5d8f-9d36-3f12e92a4dc8
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br tr  fixed 6994897e7880: P2 M Formalism Main Notions Wach Coordinates Br tr  fixed 6994897e7880
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br tr  fixed 6994897e7880 construction uses the P2 M Formalism Main Notions Wach Coordinates Br tr  fixed 6994897e7880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L132-L134

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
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
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_tr__fixed_6994897e7880 (T : LocLat G Qp LL O) (x : W.DD T) (hx : ∀ δ ∈ W.DelF, W.γD T δ x = x) :
    trΔ W T x = ((W.DelF.card : ℕ) : O) • x := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«trΔ_fixed» := P2M_Formalism_MainNotions_WachCoordinates_Br_tr__fixed_6994897e7880
