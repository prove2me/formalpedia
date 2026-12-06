-- Prove2me | Theorems.hex_4e.hex_9d.Thm_GlobalTheory_JacLineSplit_Eigen_comm_of_scalar
-- name    : GlobalTheory.JacLineSplit.Eigen.comm_of_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:13:43.071385+00:00
-- url     : https://prove2.me/theorems/4e9d5825-e50a-544d-ae89-fa9a1eb8add6
-- title:
--   Eigen: comm of scalar
-- statement:
--   The Eigen construction uses the comm of scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L159-L166

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.JacLineSplit GlobalTheory.JacLineSplit.Eigen
open GlobalTheory.LeviBlockExponentLocal GlobalTheory.SplitWeil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}

theorem GlobalTheory.JacLineSplit.Eigen.comm_of_scalar {β : Type} {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (x : Levi k m') (s : β → kˣ) (hx : ∀ j, x j = Matrix.GeneralLinearGroup.scalar (m' j) (s j))
    (y : Levi k m') : y * x = x * y := by sorry
