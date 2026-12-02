-- Prove2me | Theorems.hex_93.hex_d1.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFP____1540625d9165
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFP____1540625d9165
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:33.246489+00:00
-- url     : https://prove2.me/theorems/93d178f6-6207-5297-87ba-85860268451b
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Gal In FP    1540625d9165: P2 M Formalism Main Notions N Ln17 PCut Bound Gal In FP    1540625d9165
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Gal In FP    1540625d9165 construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Gal In FP    1540625d9165 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InIOfMemPi0Lattice.lean#L193-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InIOfMemPi0Lattice.lean#L193-L200

import Definitions.hex_7a.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsRhoZeroOfPi0
import Definitions.hex_b9.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InIOfMemPi0Lattice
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundGal
open Formalism.MainNotions.N.Ln17.PCutBoundRep Formalism.MainNotions.N.Ln17.PCutBoundRho
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}
variable {c' : ZMod n} {e : ℕ} {Λ : LetA O n}

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFP____1540625d9165 (hT : IsCrys PD T.ρ) (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W)
    (hΛ : ∃ R ∈ W.AΔ, ∃ R' ∈ W.AΔ, R * R' = 1 ∧ W.γA W.gam Λ = R * Λ) {x : W.DD T}
    (h : InFP W T c' e 1 (Λ • x)) : InFP W T c' e 1 (Λ • W.γ T x) := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundGal».«InFPΛ_γ» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundGal_InFP____1540625d9165
