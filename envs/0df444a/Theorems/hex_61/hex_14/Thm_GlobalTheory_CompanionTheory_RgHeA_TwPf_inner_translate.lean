-- Prove2me | Theorems.hex_61.hex_14.Thm_GlobalTheory_CompanionTheory_RgHeA_TwPf_inner_translate
-- name    : GlobalTheory.CompanionTheory.RgHeA.TwPf.inner_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:20:54.696763+00:00
-- url     : https://prove2.me/theorems/61140dcd-b68d-57eb-8f2e-e7edd28932f3
-- title:
--   Tw Pf: inner translate
-- statement:
--   The Tw Pf construction uses the inner translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L25-L29

import Mathlib
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_bf.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntertwinerAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.RgHeA
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.TwPf
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {ρ : Γ → (A →L[ℂ] A)}

theorem GlobalTheory.CompanionTheory.RgHeA.TwPf.inner_translate (hU : IsU ρ) (a g b : Γ) (u : A) :
    ⟪ρ a u, ρ g (ρ b u)⟫_ℂ = ⟪u, ρ (a⁻¹ * g * b) u⟫_ℂ := by sorry
