-- Prove2me | Theorems.hex_4f.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_scalar
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:36.948232+00:00
-- url     : https://prove2.me/theorems/4f9c99d3-d4ee-511c-bdcc-54d8ccc04020
-- title:
--   Trace Integrality: row Act scalar
-- statement:
--   The Trace Integrality construction uses the row Act scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L129-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L129-L139

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_scalar (t : K) :
    Formalism.GradedWeylDivisibility.rowAct K (r := n) (n := n) ((t • 1 : Matrix (Fin n) (Fin n) K))ᵀ = aeval fun v => C t * X v := by sorry
