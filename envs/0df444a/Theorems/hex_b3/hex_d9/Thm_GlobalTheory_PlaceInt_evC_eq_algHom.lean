-- Prove2me | Theorems.hex_b3.hex_d9.Thm_GlobalTheory_PlaceInt_evC_eq_algHom
-- name    : GlobalTheory.PlaceInt.evC_eq_algHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:18.383986+00:00
-- url     : https://prove2.me/theorems/b3d9fabc-b357-5388-af65-621c6cc9eefa
-- title:
--   Place Int: ev C eq alg Hom
-- statement:
--   The Place Int construction uses the ev C eq alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L84-L90

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt
variable {V : Type} [CommRing V] [IsLocalRing V]
variable [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
variable {σ τ : Type} [Finite σ] [Finite τ]

theorem GlobalTheory.PlaceInt.evC_eq_algHom (a : σ → MvPowerSeries τ V)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) ∈ maximalIdeal V)
    (ψ : MvPowerSeries σ V →ₐ[V] MvPowerSeries τ V) (hψ : ∀ j, ψ (MvPowerSeries.X j) = a j)
    (f : MvPowerSeries σ V) : evC a f = ψ f := by sorry
