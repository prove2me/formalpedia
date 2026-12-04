-- Prove2me | Theorems.hex_86.hex_82.Thm_GlobalTheory_CompanionTheory_RgHeA_TwPf_map_mul_apply
-- name    : GlobalTheory.CompanionTheory.RgHeA.TwPf.map_mul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:20:20.294205+00:00
-- url     : https://prove2.me/theorems/868224b4-d692-53cc-9c6c-aba38dda7b0e
-- title:
--   Tw Pf: map mul apply
-- statement:
--   The Tw Pf construction uses the map mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntertwinerAdjoint.lean#L21-L23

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

theorem GlobalTheory.CompanionTheory.RgHeA.TwPf.map_mul_apply (hU : IsU ρ) (g h : Γ) (x : A) : ρ (g * h) x = ρ g (ρ h x) := by sorry
