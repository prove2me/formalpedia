-- Prove2me | Theorems.hex_8f.hex_de.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_det_diagPow
-- name    : GroundTheory.Automorphic.GodementJacquet.modulus_det_diagPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:17:29.813258+00:00
-- url     : https://prove2.me/theorems/8fde7cb3-2afa-5b27-81f2-255a5b3aeee7
-- title:
--   Godement Jacquet: modulus det diag Pow
-- statement:
--   The Godement Jacquet construction uses the modulus det diag Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L90-L93

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.modulus_det_diagPow (μ : Fin n → ℤ) :
    LocalField.modulus ((Cartan.diagPow F n μ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      ∏ i, LocalField.modulus ((uniformizer F : F) ^ μ i) := by sorry
