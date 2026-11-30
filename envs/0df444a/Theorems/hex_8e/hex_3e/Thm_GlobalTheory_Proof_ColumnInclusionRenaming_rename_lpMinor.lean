-- Prove2me | Theorems.hex_8e.hex_3e.Thm_GlobalTheory_Proof_ColumnInclusionRenaming_rename_lpMinor
-- name    : GlobalTheory.Proof.ColumnInclusionRenaming.rename_lpMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:19:14.106568+00:00
-- url     : https://prove2.me/theorems/8e3e25e2-d315-57e1-9616-aae9ba51b34f
-- title:
--   Column Inclusion Renaming: rename lp Minor
-- statement:
--   The Column Inclusion Renaming construction uses the rename lp Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L29-L35

import Mathlib
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ExtensionSingularValues
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnInclusionRenaming
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Proof.ColumnInclusionRenaming.rename_lpMinor {n₀ n₁ r : ℕ} (h : n₀ ≤ n₁) (s : ℕ) (hr : s ≤ r) (hs : s ≤ n₀) :
    rename (colIncl h r) (lpMinor ℂ s hr hs) = lpMinor ℂ s hr (hs.trans h) := by sorry
