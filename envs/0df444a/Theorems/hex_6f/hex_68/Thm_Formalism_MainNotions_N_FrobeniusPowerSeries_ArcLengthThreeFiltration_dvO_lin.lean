-- Prove2me | Theorems.hex_6f.hex_68.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_dvO_lin
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.dvO_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:52.156421+00:00
-- url     : https://prove2.me/theorems/6f68c7b3-e2bf-54e0-a01f-371389b03fc0
-- title:
--   Arc Length Three Filtration: dv O lin
-- statement:
--   The Arc Length Three Filtration construction uses the dv O lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvOSmulO.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvOSmulO.lean#L34-L39

import Definitions.hex_0e.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ProdTwoLevelsEqConst
import Definitions.hex_c8.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairXIff
import Definitions.hex_86.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvOSmulO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
open PowerSeries
variable {W : LocWach PD LL O v n} (Br : PhiBridge W)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.dvO_lin (T : LocLat G Qp LL O) (e : ℕ) {d : ℕ} (b : Fin d → W.DD T) {I : ℕ} (t : Fin I → O)
    (c : Fin I → Fin d → O) :
    dvO W T e b (fun k => ∑ i, t i * c i k) = ∑ i, algebraMap O LL (t i) • dvO W T e b (c i) := by sorry
