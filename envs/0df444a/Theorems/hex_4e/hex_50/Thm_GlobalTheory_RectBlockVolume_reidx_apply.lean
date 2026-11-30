-- Prove2me | Theorems.hex_4e.hex_50.Thm_GlobalTheory_RectBlockVolume_reidx_apply
-- name    : GlobalTheory.RectBlockVolume.reidx_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:10.717588+00:00
-- url     : https://prove2.me/theorems/4e50a894-101f-533e-a4f3-f18181b0cf86
-- title:
--   Rect Block Volume: reidx apply
-- statement:
--   The Rect Block Volume construction uses the reidx apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L56-L60

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]

theorem GlobalTheory.RectBlockVolume.reidx_apply (r a' b' : ℕ) (y : Matrix (Fin r ⊕ Fin b') (Fin r ⊕ Fin a') k) (i : Fin r ⊕ Fin b')
    (j : Fin r ⊕ Fin a') : reidx r a' b' y (finSumFinEquiv i) (finSumFinEquiv j) = y i j := by sorry
