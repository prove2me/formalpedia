-- Prove2me | Theorems.hex_ca.hex_59.Thm_GlobalTheory_NMulEndo_isHom_nmul
-- name    : GlobalTheory.NMulEndo.isHom_nmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:43:49.791679+00:00
-- url     : https://prove2.me/theorems/ca5936a2-baf0-5662-9ad9-03840b99e2e6
-- title:
--   NMul Endo: is Hom nmul
-- statement:
--   The NMul Endo construction uses the is Hom nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomNmulOfIsLaw.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomNmulOfIsLaw.lean#L137-L155

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_5d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLaw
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMulEndo
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.NMulEndo.isHom_nmul : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R),
    IsLaw μ → ∀ k : ℕ, IsHom μ μ (nmul μ k) := by sorry
