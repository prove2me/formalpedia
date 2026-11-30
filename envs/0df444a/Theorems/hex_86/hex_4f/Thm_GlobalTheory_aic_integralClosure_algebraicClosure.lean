-- Prove2me | Theorems.hex_86.hex_4f.Thm_GlobalTheory_aic_integralClosure_algebraicClosure
-- name    : GlobalTheory.aic_integralClosure_algebraicClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:51.922307+00:00
-- url     : https://prove2.me/theorems/864fb886-3082-5a08-a8a4-890a6e782bf5
-- title:
--   Global Theory: aic integral Closure algebraic Closure
-- statement:
--   The Global Theory construction uses the aic integral Closure algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIntegralClosureAlgClosu.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIntegralClosureAlgClosu.lean#L10-L24

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIntegralClosureAlgClosu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.aic_integralClosure_algebraicClosure :
    ∀ (D : Type) [CommRing D] [IsDomain D], AIC (integralClosure D (AlgebraicClosure (FractionRing D))) := by sorry
