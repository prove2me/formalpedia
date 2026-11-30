-- Prove2me | Theorems.hex_7c.hex_51.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAc_sum_mem__35c5ab708d0e
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAc_sum_mem__35c5ab708d0e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:29.184653+00:00
-- url     : https://prove2.me/theorems/7c5152ba-2556-5564-8c79-0dd513c33391
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DYAc sum mem  35c5ab708d0e: P2 M Formalism Main Notions N Frobenius Power Series DYAc sum mem  35c5ab708d0e
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DYAc sum mem  35c5ab708d0e construction uses the P2 M Formalism Main Notions N Frobenius Power Series DYAc sum mem  35c5ab708d0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulOMem.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulOMem.lean#L47-L50

import Definitions.hex_28.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QALetterNe
import Definitions.hex_56.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Imports
import Definitions.hex_c8.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulOMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAc_sum_mem__35c5ab708d0e (W : LocWach PD LL O v n) {T : LocLat G Qp LL O} {i : ZMod n} {ι : Type*} (s : Finset ι)
    (f : ι → W.DD T) (hf : ∀ j ∈ s, Formalism.MainNotions.LiftingTheory.InNΔi W T i (f j)) :
    Formalism.MainNotions.LiftingTheory.InNΔi W T i (∑ j ∈ s, f j) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DYAc».«sum_mem'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAc_sum_mem__35c5ab708d0e
