-- Prove2me | Theorems.hex_c2.hex_42.Thm_GlobalTheory_CompanionTheory_CellOff_intertwining_eq_zero
-- name    : GlobalTheory.CompanionTheory.CellOff.intertwining_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:53:28.370255+00:00
-- url     : https://prove2.me/theorems/c242361e-d2cf-52e5-a439-af18787dd642
-- title:
--   Cell Off: intertwining eq zero
-- statement:
--   The Cell Off construction uses the intertwining eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L13-L24

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff

theorem GlobalTheory.CompanionTheory.CellOff.intertwining_eq_zero {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (φ : ρ.IntertwiningMap σ) (x : G) (l m : ℂ) (h₁ : ∀ v, ρ x v = l • v) (h₂ : ∀ w, σ x w = m • w)
    (hne : l ≠ m) : φ.toLinearMap = 0 := by sorry
