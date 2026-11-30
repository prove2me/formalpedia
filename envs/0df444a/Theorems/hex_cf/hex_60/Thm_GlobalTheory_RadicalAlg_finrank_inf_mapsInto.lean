-- Prove2me | Theorems.hex_cf.hex_60.Thm_GlobalTheory_RadicalAlg_finrank_inf_mapsInto
-- name    : GlobalTheory.RadicalAlg.finrank_inf_mapsInto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:15.113962+00:00
-- url     : https://prove2.me/theorems/cf6082de-dfed-5359-b021-417d219a5508
-- title:
--   Radical Alg: finrank inf maps Into
-- statement:
--   The Radical Alg construction uses the finrank inf maps Into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L56-L77

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.RadicalAlg.finrank_inf_mapsInto (S : Submodule K (V →ₗ[K] V)) (U U' : Submodule K V) (hU : U ≤ U')
    (h1 : mapsInto U ⊥ ≤ S) (h2 : S ≤ mapsInto U U) :
    (Module.finrank K ↥(S ⊓ mapsInto U' U) : ℤ) = Module.finrank K S -
      ((Module.finrank K U' : ℤ) - Module.finrank K U) *
        ((Module.finrank K V : ℤ) - Module.finrank K U) := by sorry
