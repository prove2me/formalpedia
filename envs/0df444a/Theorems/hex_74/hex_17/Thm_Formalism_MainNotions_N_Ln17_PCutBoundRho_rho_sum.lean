-- Prove2me | Theorems.hex_74.hex_17.Thm_Formalism_MainNotions_N_Ln17_PCutBoundRho_rho_sum
-- name    : Formalism.MainNotions.N.Ln17.PCutBoundRho.rho_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:39.358971+00:00
-- url     : https://prove2.me/theorems/74179400-ee1e-4e93-90bc-9153bbd1d392
-- title:
--   PCut Bound Rho: rho sum
-- statement:
--   The PCut Bound Rho construction uses the rho sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L59-L71

import Definitions.hex_63.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVAeval
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_7a.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsRhoZeroOfPi0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundRho
open Formalism.MainNotions.N.Ln17.PCutBoundRep
variable {W : LocWach PD LL O v n} {A : ArcP n} {c : ZMod n} {T : LocLat G Qp LL O}
  (hRelay : RelayCore W) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hl : 5 ≤ PD.p) (hA : A.OK) (hc : c ∈ A.cuts)
  (hW : Win W A T)
include hRelay hcase hl hA hc hW

theorem Formalism.MainNotions.N.Ln17.PCutBoundRho.rho_sum {ι : Type} (s : Finset ι) (w : ι → W.DD T) (x : ι → LatticeCohomology T.L)
    (hw : ∀ i ∈ s, InI W T c (w i)) (h : ∀ i ∈ s, IsRho W A T c (w i) (x i)) :
    IsRho W A T c (∑ i ∈ s, w i) (∑ i ∈ s, x i) := by sorry
