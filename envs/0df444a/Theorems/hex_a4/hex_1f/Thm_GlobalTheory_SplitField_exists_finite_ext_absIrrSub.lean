-- Prove2me | Theorems.hex_a4.hex_1f.Thm_GlobalTheory_SplitField_exists_finite_ext_absIrrSub
-- name    : GlobalTheory.SplitField.exists_finite_ext_absIrrSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:58.522739+00:00
-- url     : https://prove2.me/theorems/a41fa097-5198-5955-9a8a-10962891ea93
-- title:
--   Split Field: exists finite ext abs Irr Sub
-- statement:
--   The Split Field construction uses the exists finite ext abs Irr Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteExtAbsIrrSub.lean#L13-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteExtAbsIrrSub.lean#L13-L62

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_55.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedOfIsIrrSubOfIsAlgClosedStatement
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtensionStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubrepIsoSummandOfIsInternalStatement
import Definitions.hex_7b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInternalStableDecompositionDescendsToSubfiStatement
import Definitions.hex_e6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteExtAbsIrrSub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.exists_finite_ext_absIrrSub : ∀ {K Γ ι : Type} [Field K] [Group Γ] [Finite ι] {a : ℕ} (ρ : ι → (Γ →* GL (Fin a) K)), (∀ j, IsSSRep (mapRep (algebraMap K (AlgebraicClosure K)) (ρ j))) → ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K'), ∀ j W, IsIrrSub (mapRep (algebraMap K K') (ρ j)) W → AbsIrrSub (mapRep (algebraMap K K') (ρ j)) W := by sorry
