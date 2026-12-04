-- Prove2me | Theorems.hex_b8.hex_53.Thm_GlobalTheory_NLink_RowBSize_ratIn_of_not_lt
-- name    : GlobalTheory.NLink.RowBSize.ratIn_of_not_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:01.801302+00:00
-- url     : https://prove2.me/theorems/b85320ae-8fea-58f7-9361-18af7785d640
-- title:
--   Row BSize: rat In of not lt
-- statement:
--   The Row BSize construction uses the rat In of not lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableFromDataRowBRowEntries.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableFromDataRowBRowEntries.lean#L16-L18

import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_8c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableFromDataRowBRowEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.RowBSize
open Classical

theorem GlobalTheory.NLink.RowBSize.ratIn_of_not_lt {x y : ℝ} (h : ¬ x < y) : Formalism.MainNotions.N.ratIn x y = 0 := by sorry
