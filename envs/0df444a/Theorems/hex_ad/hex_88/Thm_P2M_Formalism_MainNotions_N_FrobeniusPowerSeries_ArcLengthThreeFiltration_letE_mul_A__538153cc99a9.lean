-- Prove2me | Theorems.hex_ad.hex_88.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_letE_mul_A__538153cc99a9
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_letE_mul_A__538153cc99a9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:34:56.721966+00:00
-- url     : https://prove2.me/theorems/ad8847e7-89fc-4357-9cd2-999c8606e8bd
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration let E mul A  538153cc99a9: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration let E mul A
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration let E mul A  538153cc99a9 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration let E mul A  538153cc99a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ProdTwoLevelsEqConst.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ProdTwoLevelsEqConst.lean#L80-L90

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_64.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenThreeThickLetters
import Definitions.hex_0e.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ProdTwoLevelsEqConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [IsDomain O] [IsDiscreteValuationRing O]
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
open PowerSeries
variable {W : LocWach PD LL O v n} (Br : PhiBridge W)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_letE_mul_A__538153cc99a9 (a : ZMod n) {u : LetA O n} (hu : u ∈ W.AΔ) :
    ∃ U : PowerSeries O, letE a * u = letE a * Br.cst U := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthThreeFiltration».«letE_mul_AΔ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_letE_mul_A__538153cc99a9
