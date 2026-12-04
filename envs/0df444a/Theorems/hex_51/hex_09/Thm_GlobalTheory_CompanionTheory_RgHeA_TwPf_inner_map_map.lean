-- Prove2me | Theorems.hex_51.hex_09.Thm_GlobalTheory_CompanionTheory_RgHeA_TwPf_inner_map_map
-- name    : GlobalTheory.CompanionTheory.RgHeA.TwPf.inner_map_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:20:44.074671+00:00
-- url     : https://prove2.me/theorems/510921d1-106f-500b-ae09-141e94586d37
-- title:
--   Tw Pf: inner map map
-- statement:
--   The Tw Pf construction uses the inner map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L16-L19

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

theorem GlobalTheory.CompanionTheory.RgHeA.TwPf.inner_map_map (hU : IsU ρ) (g : Γ) (x y : A) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
