-- Prove2me | Theorems.hex_89.hex_f2.Thm_GlobalTheory_WigSh_exists_shifted_types_lower_bound
-- name    : GlobalTheory.WigSh.exists_shifted_types_lower_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:23:10.922937+00:00
-- url     : https://prove2.me/theorems/89f259a1-801d-5f0d-a355-f7724dd32bcc
-- title:
--   Wig Sh: exists shifted types lower bound
-- statement:
--   The Wig Sh construction uses the exists shifted types lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsShiftedTypesLowerBound.lean#L19-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsShiftedTypesLowerBound.lean#L19-L65

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_07.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainLoweringStatement
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaisingStatement
import Definitions.hex_3a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HypAndAdj
import Definitions.hex_f4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntCoordsOfRegularParam
import Definitions.hex_a3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointApplyOfNormPreserving
import Definitions.hex_0b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqAdjointAddGeOfJointEigenspaces
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChainLowerBound
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory GlobalTheory.WigSh

theorem GlobalTheory.WigSh.exists_shifted_types_lower_bound : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : Mx k r → (V →L[ℂ] V)) (u : ℕ → ℝ) (l n₀ : ℕ) (b : ℝ), inWb k r z → 0 < Tz k r z → IsType k r z π u → (∀ i ∈ Finset.Icc 1 (k - 1), ∃ N : ℕ, u i - u (i + 1) = (N : ℝ) + 1) → 1 ≤ l → l < k → 2 * (n₀ : ℝ) + 1 ≤ u l - u (l + 1) → (∀ i ∈ Finset.Icc 1 k, |u i| ≤ b) → (n₀ : ℝ) ≤ b → 1 ≤ b → ∃ (Vp : Type) (_ : NormedAddCommGroup Vp) (_ : InnerProductSpace ℂ Vp) (_ : FiniteDimensional ℂ Vp) (Vm : Type) (_ : NormedAddCommGroup Vm) (_ : InnerProductSpace ℂ Vm) (_ : FiniteDimensional ℂ Vm) (πp : Mx k r → (Vp →L[ℂ] Vp)) (πm : Mx k r → (Vm →L[ℂ] Vm)) (Ap : (Fin (2 * r + k + 1) → ℂ) → (Vp →L[ℂ] V)) (Am : (Fin (2 * r + k + 1) → ℂ) → (Vm →L[ℂ] V)), IsType k r z πp (Function.update u (l + 1) (u (l + 1) + (n₀ : ℝ))) ∧ IsType k r z πm (Function.update u l (u l - (n₀ : ℝ))) ∧ GlobalTheory.WigSh.WigMap k r z πp π n₀ Ap ∧ GlobalTheory.WigSh.WigMap k r z πm π n₀ Am ∧ ∀ ω, inWb k r ω → herm (Hpk k r) ω z = 0 → ∀ v : V, (herm (Hpk k r) ω ω).re ^ n₀ * ‖v‖ ^ 2 ≤ (3 * b) ^ (2 * n₀) * (‖ContinuousLinearMap.adjoint (Ap ω) v‖ ^ 2 + ‖ContinuousLinearMap.adjoint (Am ω) v‖ ^ 2) := by sorry
