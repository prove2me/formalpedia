-- Prove2me | Theorems.hex_d2.hex_9d.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____prod_545b13122be3
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____prod_545b13122be3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:41.244126+00:00
-- url     : https://prove2.me/theorems/d29df018-d4b5-51f0-88c6-15eceb24aa0c
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    prod 545b13122be3: P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    prod 545b13122be3
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    prod 545b13122be3 construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    prod 545b13122be3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L89-L106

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
variable {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____prod_545b13122be3 (hR : GS.RD W) (t : ℕ) :
    ∃ U ∈ W.AΔ, (W.φA ^ t) W.π₀ = W.π₀ * (∏ k ∈ Finset.range t, ps W k ^ (PD.p - 1)) * U := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundRho».«φpow_π₀_prod» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____prod_545b13122be3
