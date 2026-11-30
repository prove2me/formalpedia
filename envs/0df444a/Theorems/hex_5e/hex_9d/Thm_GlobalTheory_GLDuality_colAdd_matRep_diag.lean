-- Prove2me | Theorems.hex_5e.hex_9d.Thm_GlobalTheory_GLDuality_colAdd_matRep_diag
-- name    : GlobalTheory.GLDuality.colAdd_matRep_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:30.672872+00:00
-- url     : https://prove2.me/theorems/5e9d5067-948c-5885-b1d3-fa06e5a33d0f
-- title:
--   GLDuality: col Add mat Rep diag
-- statement:
--   The GLDuality construction uses the col Add mat Rep diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqRepTopVecOfUnitriangular.lean#L74-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqRepTopVecOfUnitriangular.lean#L74-L99

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericSubmoduleMonomials
import Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingEquivariantAndNeZero
import Definitions.hex_e5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMapNablaSqPad
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemDualWeylOfUnitriangularFixed
import Definitions.hex_0f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowDivEqZeroOfMatRepUnipotentFixed
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightMapDomain
import Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
import Definitions.hex_44.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOuterTprod
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorIntertwiningEqZeroOfLeft
import Definitions.hex_34.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColAddFixedOfStable
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedHomogeneousComponentColWMem
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
open GlobalTheory GlobalTheory.GLDuality

theorem GlobalTheory.GLDuality.colAdd_matRep_diag {n n' : ℕ} (t : Fin n → ℂˣ) (l j : Fin n) (c : ℂ)
    (v : MvPolynomial (Fin n' × Fin n) ℂ) :
    colAdd ℂ l j c (matRep n n' (diagGL ℂ n t, 1) v) =
      matRep n n' (diagGL ℂ n t, 1) (colAdd ℂ l j (c * t j * (t l)⁻¹) v) := by sorry
