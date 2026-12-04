-- Prove2me | Theorems.hex_5e.hex_21.Thm_GlobalTheory_WigSh_wigner_step_raise
-- name    : GlobalTheory.WigSh.wigner_step_raise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:23:07.61836+00:00
-- url     : https://prove2.me/theorems/5e21510b-65e3-57f4-a685-46cc7e73ede8
-- title:
--   Wig Sh: wigner step raise
-- statement:
--   The Wig Sh construction uses the wigner step raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerStepRaisingUnitaryComplement.lean#L32-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerStepRaisingUnitaryComplement.lean#L32-L83

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_ea.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameExtension
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpNormSumSmulSqLe
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HypAndAdj
import Definitions.hex_c4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriRaisingSubmoduleGlSuccStatement
import Definitions.hex_1e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTypeOfIrreducibleStable
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoefHasDerivAt
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
import Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplement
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

theorem GlobalTheory.WigSh.wigner_step_raise : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (n r : ℕ) (z : (Fin (2 * r + (n + 1) + 1) → ℂ)) (π : Mx (n + 1) r → (V →L[ℂ] V)) (u : ℕ → ℝ) (β : ℂ) (L : Fin (n + 1) → ℤ) (B : Fin (n + 1) → (Fin (2 * r + (n + 1) + 1) → ℂ)) (l : Fin (n + 1)), inWb (n + 1) r z → 0 < Tz (n + 1) r z → IsType (n + 1) r z π u → StrictAnti L → (∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L j : ℂ)) → IsFrameOf (n + 1) r [z] B → (∀ j, L j ≠ L l + 1) → ∃ (V₂ : Type) (_ : NormedAddCommGroup V₂) (_ : InnerProductSpace ℂ V₂) (_ : FiniteDimensional ℂ V₂) (π₂ : Mx (n + 1) r → (V₂ →L[ℂ] V₂)) (A : (Fin (2 * r + (n + 1) + 1) → ℂ) → (V₂ →L[ℂ] V)), IsType (n + 1) r z π₂ (Function.update u ((l : ℕ) + 1) (u ((l : ℕ) + 1) + 1)) ∧ GlobalTheory.WigSh.WigMap (n + 1) r z π₂ π 1 A ∧ ∀ (M : Fin n → ℤ) (v : V), v ∈ CapSp (subA (EB π B)) (shf β M) → A (B (Fin.last n)) (ContinuousLinearMap.adjoint (A (B (Fin.last n))) v) = ((GlobalTheory.WigSh.wP L M l : ℝ) : ℂ) • v := by sorry
