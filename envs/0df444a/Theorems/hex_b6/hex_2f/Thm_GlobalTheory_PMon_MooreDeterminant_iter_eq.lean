-- Prove2me | Theorems.hex_b6.hex_2f.Thm_GlobalTheory_PMon_MooreDeterminant_iter_eq
-- name    : GlobalTheory.PMon.MooreDeterminant.iter_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:59:07.12747+00:00
-- url     : https://prove2.me/theorems/b62f58f0-28a8-5819-bd27-be60e4ed8cfa
-- title:
--   Moore Determinant: iter eq
-- statement:
--   The Moore Determinant construction uses the iter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MooreDeterminantCrisPlusNeZero.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MooreDeterminantCrisPlusNeZero.lean#L30-L30

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrisPlusFrobEigenvectorRatioPadicStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_5c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.MooreDeterminant
variable {B Q : Type} [CommRing B] [IsDomain B] [Field Q] [Algebra Q B]

theorem GlobalTheory.PMon.MooreDeterminant.iter_eq (φ : B →+* B) (m : ℕ) : ⇑(φ ^ m) = (⇑φ)^[m] := by sorry
