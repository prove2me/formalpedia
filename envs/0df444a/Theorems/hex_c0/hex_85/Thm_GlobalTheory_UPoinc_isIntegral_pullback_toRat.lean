-- Prove2me | Theorems.hex_c0.hex_85.Thm_GlobalTheory_UPoinc_isIntegral_pullback_toRat
-- name    : GlobalTheory.UPoinc.isIntegral_pullback_toRat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:12:49.876617+00:00
-- url     : https://prove2.me/theorems/c0853566-e18f-5fda-8213-efe71bf39ad1
-- title:
--   UPoinc: is Integral pullback to Rat
-- statement:
--   The UPoinc construction uses the is Integral pullback to Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralPullbackRationalSaturationModelOpen.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralPullbackRationalSaturationModelOpen.lean#L22-L54

import Mathlib
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_04.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralPullbackRationalSaturationModelOpen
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
open GlobalTheory GlobalTheory.UPoinc

theorem GlobalTheory.UPoinc.isIntegral_pullback_toRat : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [CharZero Ω] (M : RatModel o Ω) (U₀ : M.Z.Opens) (R : Subalgebra o Ω) (u₀ : U₀.toScheme ⟶ Sp R), (U₀ : Set M.Z).Nonempty → (∀ x : Sp Ω ⟶ U₀.toScheme, x ≫ U₀.ι = M.pt → x ≫ u₀ = spMap R.val.toRingHom) → IsIntegral (pullback u₀ (spMap (toRat R))) ∧ ∃ pt : Sp Ω ⟶ pullback u₀ (spMap (toRat R)), pt ≫ pullback.fst _ _ ≫ U₀.ι = M.pt ∧ Dense (Set.range pt) := by sorry
