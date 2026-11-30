-- Prove2me | Theorems.hex_85.hex_7f.Thm_GlobalTheory_CellLowerScalar_det_scalar_fin
-- name    : GlobalTheory.CellLowerScalar.det_scalar_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:46:13.368706+00:00
-- url     : https://prove2.me/theorems/857f4f5e-eb20-4cd5-975c-7abf417bbd92
-- title:
--   Cell Lower Scalar: det scalar fin
-- statement:
--   The Cell Lower Scalar construction uses the det scalar fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L13-L16

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellLowerScalar
open GlobalTheory.SplitWeil

theorem GlobalTheory.CellLowerScalar.det_scalar_fin {k : Type} [Field k] (n : ℕ) (t : kˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) t) = t ^ n := by sorry
