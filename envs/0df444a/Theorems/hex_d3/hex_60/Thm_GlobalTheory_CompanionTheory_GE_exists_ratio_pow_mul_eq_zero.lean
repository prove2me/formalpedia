-- Prove2me | Theorems.hex_d3.hex_60.Thm_GlobalTheory_CompanionTheory_GE_exists_ratio_pow_mul_eq_zero
-- name    : GlobalTheory.CompanionTheory.GE.exists_ratio_pow_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:09.491589+00:00
-- url     : https://prove2.me/theorems/d3607f67-d699-528b-ab66-1333300a6422
-- title:
--   GE: exists ratio pow mul eq zero
-- statement:
--   The GE construction uses the exists ratio pow mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartVanishingKillsFormMulPow.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartVanishingKillsFormMulPow.lean#L40-L70

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace resG)
open GlobalTheory.ProjSpace (chart formOn ratioOn ratio)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GE.exists_ratio_pow_mul_eq_zero {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) [QuasiCompact φ] (n : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous n) (k : Fin (N + 1))
    (h0 : (φ.app (chart R N k)).hom (formOn (chart R N k) k le_rfl n f hf) = 0)
    (j : Fin (N + 1)) :
    ∃ m : ℕ, (φ.app (chart R N j)).hom (ratio R N j k) ^ m *
      (φ.app (chart R N j)).hom (formOn (chart R N j) j le_rfl n f hf) = 0 := by sorry
