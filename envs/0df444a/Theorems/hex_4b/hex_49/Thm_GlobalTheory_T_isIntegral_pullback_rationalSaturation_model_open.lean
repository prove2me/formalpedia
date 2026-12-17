-- Prove2me | Theorems.hex_4b.hex_49.Thm_GlobalTheory_T_isIntegral_pullback_rationalSaturation_model_open
-- name    : GlobalTheory.T.isIntegral_pullback_rationalSaturation_model_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:17:03.067406+00:00
-- url     : https://prove2.me/theorems/4b493054-6fb3-59a5-b626-90398b9022e9
-- title:
--   T: is Integral pullback rational Saturation model open
-- statement:
--   The T construction uses the is Integral pullback rational Saturation model open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralPullbackRationalSaturationModelOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralPullbackRationalSaturationModelOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralPullbackRationalSaturationModelOpen
import Mathlib
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_eb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralPullbackRationalSaturationModelOpenStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models GlobalTheory.UPoinc GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_pullback_rationalSaturation_model_open : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [CharZero Ω] (M : RatModel o Ω) (U₀ : M.Z.Opens) (R : Subalgebra o Ω) (u₀ : U₀.toScheme ⟶ Sp R), (U₀ : Set M.Z).Nonempty → (∀ x : Sp Ω ⟶ U₀.toScheme, x ≫ U₀.ι = M.pt → x ≫ u₀ = spMap R.val.toRingHom) → IsIntegral (pullback u₀ (spMap (toRat R))) ∧ ∃ pt : Sp Ω ⟶ pullback u₀ (spMap (toRat R)), pt ≫ pullback.fst _ _ ≫ U₀.ι = M.pt ∧ Dense (Set.range pt) := by sorry
