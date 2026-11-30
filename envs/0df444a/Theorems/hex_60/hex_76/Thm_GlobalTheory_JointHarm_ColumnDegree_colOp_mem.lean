-- Prove2me | Theorems.hex_60.hex_76.Thm_GlobalTheory_JointHarm_ColumnDegree_colOp_mem
-- name    : GlobalTheory.JointHarm.ColumnDegree.colOp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:12:41.553944+00:00
-- url     : https://prove2.me/theorems/607657d8-fe8e-5215-97dd-ba7670fb5f4b
-- title:
--   Column Degree: col Op mem
-- statement:
--   The Column Degree construction uses the col Op mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L39-L44

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimirStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ColumnDegree

theorem GlobalTheory.JointHarm.ColumnDegree.colOp_mem {σ I J : Type} [Fintype I] (z : I × J → σ) (a b : J) (N : ℕ)
    (Q : MvPolynomial σ ℂ) (hQ : Q ∈ restrictTotalDegree σ ℂ N) :
    colOp ℂ z a b Q ∈ restrictTotalDegree σ ℂ N := by sorry
