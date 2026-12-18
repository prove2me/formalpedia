-- Prove2me | Theorems.hex_51.hex_e0.Thm_GlobalTheory_T_finiteDimensional_of_finite_subring_hom_of_fractions
-- name    : GlobalTheory.T.finiteDimensional_of_finite_subring_hom_of_fractions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:46:51.243081+00:00
-- url     : https://prove2.me/theorems/51e00511-0c20-5c56-adfc-084a9bdec829
-- title:
--   T: finite Dimensional of finite subring hom of fractions
-- statement:
--   The T construction uses the finite Dimensional of finite subring hom of fractions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalOfFiniteSubringFractionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDimensionalOfFiniteSubringFractionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_19.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalOfFiniteSubringFraction
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalOfFiniteSubringFractionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_of_finite_subring_hom_of_fractions : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (B : Subring K) (B' : Subring L) (φ : B →+* B'), (∀ x : B, (φ x : L) = algebraMap K L x) → φ.Finite → (∀ y : L, ∃ a ∈ B', ∃ b ∈ B', b ≠ 0 ∧ y * b = a) → FiniteDimensional K L := by sorry
