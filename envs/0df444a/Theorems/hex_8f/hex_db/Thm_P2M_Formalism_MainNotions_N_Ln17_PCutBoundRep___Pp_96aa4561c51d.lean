-- Prove2me | Theorems.hex_8f.hex_db.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___Pp_96aa4561c51d
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___Pp_96aa4561c51d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:32.997603+00:00
-- url     : https://prove2.me/theorems/8fdb9eeb-3348-592a-a3f5-23744e213134
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Rep   Pp 96aa4561c51d: P2 M Formalism Main Notions N Ln17 PCut Bound Rep   Pp 96aa4561c51d
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Rep   Pp 96aa4561c51d construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Rep   Pp 96aa4561c51d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L67-L77

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e5.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InFPOfMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundRep
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___Pp_96aa4561c51d (hT : IsCrys PD T.ρ) (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) {c : ZMod n} {e : ℕ} {y : W.DD T}
    (hy : y ∈ Pp W T c e) : W.γ T y ∈ Pp W T c e := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundRep».«γ_Pp» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___Pp_96aa4561c51d
