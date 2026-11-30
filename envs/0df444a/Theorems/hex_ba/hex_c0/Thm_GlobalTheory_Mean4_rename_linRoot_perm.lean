-- Prove2me | Theorems.hex_ba.hex_c0.Thm_GlobalTheory_Mean4_rename_linRoot_perm
-- name    : GlobalTheory.Mean4.rename_linRoot_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:30.374165+00:00
-- url     : https://prove2.me/theorems/bac09d03-4ac6-5f2a-92de-6f85858566ef
-- title:
--   Mean4: rename lin Root perm
-- statement:
--   The Mean4 construction uses the rename lin Root perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameLinRootPerm.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameLinRootPerm.lean#L11-L15

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameLinRootPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.rename_linRoot_perm {ι : Type} [Fintype ι] {N : ℕ} (σ : Equiv.Perm ι) (v : ι → Fin N → ℝ) :
    rename (Prod.map σ id) (linRoot (fun ρ i => v (σ ρ) i)) = linRoot v := by sorry
