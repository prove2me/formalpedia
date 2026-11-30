-- Prove2me | Theorems.hex_a2.hex_f8.Thm_GlobalTheory_HerbFin_sat_kerMul
-- name    : GlobalTheory.HerbFin.sat_kerMul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:38:59.069911+00:00
-- url     : https://prove2.me/theorems/a2f88994-fe9c-4bc4-bb77-71ee4d939e01
-- title:
--   Herb Fin: sat ker Mul
-- statement:
--   The Herb Fin construction uses the sat ker Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEigenFiltrationPiecesAddValInt.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEigenFiltrationPiecesAddValInt.lean#L39-L47

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]

theorem GlobalTheory.HerbFin.sat_kerMul (a : S → Int0 v) (r : RS a) (Q : Type) [AddCommGroup Q] [Module (RS a) Q]
    [Module (Int0 v) Q] [IsScalarTower (Int0 v) (RS a) Q]
    (htf : ∀ (c : Int0 v) (y : Q), c ≠ 0 → c • y = 0 → y = 0) :
    GlobalTheory.IsSaturatedSubmodule (kerMul a r Q) := by sorry
