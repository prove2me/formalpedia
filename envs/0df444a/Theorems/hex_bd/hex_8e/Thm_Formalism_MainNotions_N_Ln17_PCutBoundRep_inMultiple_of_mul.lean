-- Prove2me | Theorems.hex_bd.hex_8e.Thm_Formalism_MainNotions_N_Ln17_PCutBoundRep_inMultiple_of_mul
-- name    : Formalism.MainNotions.N.Ln17.PCutBoundRep.inMultiple_of_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:06:24.882786+00:00
-- url     : https://prove2.me/theorems/bd8ee6cd-7d09-5dc3-aebc-ac6fb59da86c
-- title:
--   PCut Bound Rep: in Multiple of mul
-- statement:
--   The PCut Bound Rep construction uses the in Multiple of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L84-L95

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

theorem Formalism.MainNotions.N.Ln17.PCutBoundRep.inMultiple_of_mul {c : ZMod n} {e : ℕ} {f g : LetA O n} (hg : g ∈ W.AΔ) {x : W.DD T}
    (h : InFP W T c e (f * g) x) : InFP W T c e f x := by sorry
