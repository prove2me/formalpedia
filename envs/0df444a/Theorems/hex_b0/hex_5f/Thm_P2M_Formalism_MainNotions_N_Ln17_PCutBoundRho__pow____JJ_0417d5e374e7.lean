-- Prove2me | Theorems.hex_b0.hex_5f.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____JJ_0417d5e374e7
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____JJ_0417d5e374e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:40.801895+00:00
-- url     : https://prove2.me/theorems/b05fb4ee-34ce-5206-96ed-82f453097413
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    JJ 0417d5e374e7: P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    JJ 0417d5e374e7
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    JJ 0417d5e374e7 construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Rho  pow    JJ 0417d5e374e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L108-L122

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

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____JJ_0417d5e374e7 (hR : GS.RD W) (j M G₀ : ℕ) (h2 : 2 * G₀ ≤ (PD.p - 1) * M) :
    ∃ t ∈ W.AΔ, ((W.φA ^ j) W.π₀) ^ M = Formalism.MainNotions.LiftingTheory.JJ W j (2 * G₀) M * t := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundRho».«φpow_π₀_JJ» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho__pow____JJ_0417d5e374e7
