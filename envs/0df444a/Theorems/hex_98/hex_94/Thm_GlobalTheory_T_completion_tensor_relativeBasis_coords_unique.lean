-- Prove2me | Theorems.hex_98.hex_94.Thm_GlobalTheory_T_completion_tensor_relativeBasis_coords_unique
-- name    : GlobalTheory.T.completion_tensor_relativeBasis_coords_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:34:53.529924+00:00
-- url     : https://prove2.me/theorems/98944251-8fa6-593d-9c01-649a59de5fb6
-- title:
--   T: completion tensor relative Basis coords unique
-- statement:
--   The T construction uses the completion tensor relative Basis coords unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionTensorRelativeBasisCoordsUniqueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionTensorRelativeBasisCoordsUniqueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_45.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionTensorRelativeBasisCoordsUnique
import Mathlib
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionTensorRelativeBasisCoordsUniqueStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.completion_tensor_relativeBasis_coords_unique : ∀ (D : D7) (v : Pl D) (w : D.host.E), (∀ f : D.host.F, algebraMap D.host.F D.host.E f ≠ w) → ∀ a b : Fv D.host.F v, a ⊗ₜ[D.host.F] (1 : D.host.E) + b ⊗ₜ[D.host.F] w = 0 → a = 0 ∧ b = 0 := by sorry
