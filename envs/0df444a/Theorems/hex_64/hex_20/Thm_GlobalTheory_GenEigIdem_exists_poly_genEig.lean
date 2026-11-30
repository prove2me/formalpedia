-- Prove2me | Theorems.hex_64.hex_20.Thm_GlobalTheory_GenEigIdem_exists_poly_genEig
-- name    : GlobalTheory.GenEigIdem.exists_poly_genEig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:16.473828+00:00
-- url     : https://prove2.me/theorems/64209870-0abe-4d09-9486-0b6235fb6603
-- title:
--   Gen Eig Idem: exists poly gen Eig
-- statement:
--   The Gen Eig Idem construction uses the exists poly gen Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPoly.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPoly.lean#L44-L65

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.GenEigIdem
open Polynomial Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.GenEigIdem.exists_poly_genEig (M : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A : Module.End K M) (c : K) :
    ∃ p : K[X], p.eval c = 1 ∧
      ∀ w, aeval A ((X - C c) ^ finrank K M) (aeval A p w) = 0 := by sorry
