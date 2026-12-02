-- Prove2me | Theorems.hex_66.hex_34.Thm_KKP_normalizeVector_quadratic
-- name    : KKP.normalizeVector_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:33.218623+00:00
-- url     : https://prove2.me/theorems/66342650-2b3a-5f0c-95d6-71c8f572c572
-- title:
--   KKP: normalize Vector quadratic
-- statement:
--   The KKP construction uses the normalize Vector quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L75-L78
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L75-L78

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.normalizeVector_quadratic {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (u : n → ℝ) (hu : 0 ≤ u ⬝ᵥ u) :
    normalizeVector u ⬝ᵥ A *ᵥ normalizeVector u = (u ⬝ᵥ A *ᵥ u) / (u ⬝ᵥ u) := by sorry
