-- Prove2me | Theorems.hex_77.hex_24.Thm_GlobalTheory_FixedNormCls_valuation_eq_one_of_coord
-- name    : GlobalTheory.FixedNormCls.valuation_eq_one_of_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:18.843069+00:00
-- url     : https://prove2.me/theorems/7724fcf5-40d1-540d-863a-a13616933d26
-- title:
--   Fixed Norm Cls: valuation eq one of coord
-- statement:
--   The Fixed Norm Cls construction uses the valuation eq one of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L111-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOutsideFiniteSet.lean#L111-L138

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls

theorem GlobalTheory.FixedNormCls.valuation_eq_one_of_coord (L : Type) [Field L] [NumberField L] (v : HeightOneSpectrum ℤ)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (ε : L)
    (hε : ∀ j, v.valuation ℚ ((integralBasis L).repr (ε - 1) j) < 1) : w.valuation L ε = 1 := by sorry
