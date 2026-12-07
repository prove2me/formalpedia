-- Prove2me | Theorems.hex_9f.hex_95.Thm_GlobalTheory_MiTop_FirstVec_mul_single_mul
-- name    : GlobalTheory.MiTop.FirstVec.mul_single_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:21.081715+00:00
-- url     : https://prove2.me/theorems/9f95b704-ca24-5301-8362-f8a225c2a8e9
-- title:
--   First Vec: mul single mul
-- statement:
--   The First Vec construction uses the mul single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L60-L65

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {R : Type} [CommRing R] {ρ : ℕ}

theorem GlobalTheory.MiTop.FirstVec.mul_single_mul (U V : Matrix (Fin ρ) (Fin ρ) R) (i j : Fin ρ) (s : R) :
    U * (Matrix.single i j s * V) = Matrix.of fun p q => s * (U p i * V j q) := by sorry
