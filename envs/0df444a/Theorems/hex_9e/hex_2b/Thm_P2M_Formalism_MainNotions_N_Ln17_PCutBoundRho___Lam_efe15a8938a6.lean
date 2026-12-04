-- Prove2me | Theorems.hex_9e.hex_2b.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho___Lam_efe15a8938a6
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho___Lam_efe15a8938a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:39.802857+00:00
-- url     : https://prove2.me/theorems/9e2b6318-5252-5307-8b7f-e95d32c1b14b
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Rho   Lam efe15a8938a6: P2 M Formalism Main Notions N Ln17 PCut Bound Rho   Lam efe15a8938a6
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Rho   Lam efe15a8938a6 construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Rho   Lam efe15a8938a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsRhoZeroOfPi0.lean#L79-L87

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

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho___Lam_efe15a8938a6 (hR : GS.RD W) (A : ArcP n) (a : ZMod n) (e : ℕ) :
    ∃ R ∈ W.AΔ, ∃ R' ∈ W.AΔ, R * R' = 1 ∧ W.γA W.gam (abelian₂ W A a e) = R * abelian₂ W A a e := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundRho».«γ_Lam» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundRho___Lam_efe15a8938a6
