-- Prove2me | Theorems.hex_94.hex_a7.Thm_GlobalTheory_CompanionTheory_Inh_CharId_eval_mul_scalar
-- name    : GlobalTheory.CompanionTheory.Inh.CharId.eval_mul_scalar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:38:11.331265+00:00
-- url     : https://prove2.me/theorems/94a7cd08-4e4f-4406-a7eb-2d087accac7d
-- title:
--   Char Id: eval mul scalar
-- statement:
--   The Char Id construction uses the eval mul scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/HermitianCharacters/CharacteristicIdentity.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/HermitianCharacters/CharacteristicIdentity.lean#L18-L22

import Mathlib
import Definitions.hex_fe.hex_e0.Def_Formalism_FlagUnipotentLattices_QDetNegTranspose
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset TensorProduct Formalism.HermitianLatticeCounting.S8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Inh GlobalTheory.CompanionTheory.Inh.CharId
open Polynomial Formalism.REAL
variable {B : Type*} [Ring B] [Algebra ℂ B]

theorem GlobalTheory.CompanionTheory.Inh.CharId.eval_mul_scalar (P Q : B[X]) (u : ℂ) :
    (P * Q).eval (algebraMap ℂ B u) = P.eval (algebraMap ℂ B u) * Q.eval (algebraMap ℂ B u) := by sorry
