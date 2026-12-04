-- Prove2me | Theorems.hex_84.hex_3f.Thm_P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b
-- name    : P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:38.647929+00:00
-- url     : https://prove2.me/theorems/843f0c73-68d3-56d9-a084-1b244c142d82
-- title:
--   P2 M Global Theory Frob Descent  root pow acb1d9ad208b: P2 M Global Theory Frob Descent  root pow acb1d9ad208b
-- statement:
--   The P2 M Global Theory Frob Descent  root pow acb1d9ad208b construction uses the P2 M Global Theory Frob Descent  root pow acb1d9ad208b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L417-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L417-L422

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b (j : ℕ) : AI.εroot j ^ l ^ j = AI.ε := by sorry

alias «GlobalTheory».«FrobDescent».«εroot_pow» := P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b
