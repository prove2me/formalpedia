-- Prove2me | Theorems.hex_7a.hex_49.Thm_GlobalTheory_MulVarSpan_lineSign_sq
-- name    : GlobalTheory.MulVarSpan.lineSign_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:34:33.090582+00:00
-- url     : https://prove2.me/theorems/7a49f2a0-e60e-5bd4-9d2d-e5e08b8fa735
-- title:
--   Mul Var Span: line Sign sq
-- statement:
--   The Mul Var Span construction uses the line Sign sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L27-L28

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MulVarSpan
variable {P Q R S : ℕ}

theorem GlobalTheory.MulVarSpan.lineSign_sq (a : Ix P Q) (b : Ix R S) : lineSign a b * lineSign a b = 1 := by sorry
