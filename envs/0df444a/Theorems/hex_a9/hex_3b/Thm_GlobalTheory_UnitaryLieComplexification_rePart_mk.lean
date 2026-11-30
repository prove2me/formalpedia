-- Prove2me | Theorems.hex_a9.hex_3b.Thm_GlobalTheory_UnitaryLieComplexification_rePart_mk
-- name    : GlobalTheory.UnitaryLieComplexification.rePart_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:45.752578+00:00
-- url     : https://prove2.me/theorems/a93b751c-762f-584f-b914-49f21e48c640
-- title:
--   Unitary Lie Complexification: re Part mk
-- statement:
--   The Unitary Lie Complexification construction uses the re Part mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLieGeneratorsRep.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/UnitaryLieGeneratorsRep.lean#L65-L69

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.UnitaryLieComplexification
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.UnitaryLieComplexification.rePart_mk (hJ : Jᴴ = J) (hu : IsUnit J.det) (X Y : lieU J) :
    rePart hJ hu (X.1 + Complex.I • Y.1) = X := by sorry
