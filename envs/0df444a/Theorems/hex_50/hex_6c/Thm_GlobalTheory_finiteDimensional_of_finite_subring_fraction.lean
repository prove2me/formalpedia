-- Prove2me | Theorems.hex_50.hex_6c.Thm_GlobalTheory_finiteDimensional_of_finite_subring_fraction
-- name    : GlobalTheory.finiteDimensional_of_finite_subring_fraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:25:58.199906+00:00
-- url     : https://prove2.me/theorems/506c35fd-9508-53cc-bcee-7607e511a42a
-- title:
--   Global Theory: finite Dimensional of finite subring fraction
-- statement:
--   The Global Theory construction uses the finite Dimensional of finite subring fraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalOfFiniteSubringFraction.lean#L8-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalOfFiniteSubringFraction.lean#L8-L58

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_19.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalOfFiniteSubringFraction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory

theorem GlobalTheory.finiteDimensional_of_finite_subring_fraction :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (B : Subring K) (B' : Subring L)
      (φ : B →+* B'), (∀ x : B, (φ x : L) = algebraMap K L x) → φ.Finite →
      (∀ y : L, ∃ a ∈ B', ∃ b ∈ B', b ≠ 0 ∧ y * b = a) → FiniteDimensional K L := by sorry
