-- Prove2me | Theorems.hex_c9.hex_eb.Thm_GlobalTheory_T_isHom_nmul_of_isLaw
-- name    : GlobalTheory.T.isHom_nmul_of_isLaw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:38:33.570298+00:00
-- url     : https://prove2.me/theorems/c9eb86f4-ba87-5e20-99d7-a54696b5364f
-- title:
--   T: is Hom nmul of is Law
-- statement:
--   The T construction uses the is Hom nmul of is Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomNmulOfIsLawStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomNmulOfIsLawStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLaw
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLawStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isHom_nmul_of_isLaw : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), IsLaw μ → ∀ k : ℕ, IsHom μ μ (nmul μ k) := by sorry
