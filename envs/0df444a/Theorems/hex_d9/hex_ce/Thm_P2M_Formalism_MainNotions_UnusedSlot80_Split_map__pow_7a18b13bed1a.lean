-- Prove2me | Theorems.hex_d9.hex_ce.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:34:35.236453+00:00
-- url     : https://prove2.me/theorems/d9ce5ed0-fa50-445e-9615-452e90cdf9af
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split map  pow 7a18b13bed1a: P2 M Formalism Main Notions Unused Slot80 Split map  pow 7a18b13bed1a
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split map  pow 7a18b13bed1a construction uses the P2 M Formalism Main Notions Unused Slot80 Split map  pow 7a18b13bed1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L459-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L459-L468

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a {T T' : LocLat G Qp LL O} (f : LatHom T.L T'.L) (k : ℕ) (x : W.DD T) :
    W.map f (((W.φD T) ^ k) x) = ((W.φD T') ^ k) (W.map f x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Split».«map_φpow» := P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
