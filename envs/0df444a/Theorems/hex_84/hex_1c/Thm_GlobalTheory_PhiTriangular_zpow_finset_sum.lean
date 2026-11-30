-- Prove2me | Theorems.hex_84.hex_1c.Thm_GlobalTheory_PhiTriangular_zpow_finset_sum
-- name    : GlobalTheory.PhiTriangular.zpow_finset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:20.107135+00:00
-- url     : https://prove2.me/theorems/841cec4c-3e63-5129-a551-b14bd46ca856
-- title:
--   Phi Triangular: zpow finset sum
-- statement:
--   The Phi Triangular construction uses the zpow finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L38-L43

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S GlobalTheory.Dec
open GlobalTheory GlobalTheory.PhiTriangular

theorem GlobalTheory.PhiTriangular.zpow_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) {a : ℂ} (ha : a ≠ 0) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by sorry
