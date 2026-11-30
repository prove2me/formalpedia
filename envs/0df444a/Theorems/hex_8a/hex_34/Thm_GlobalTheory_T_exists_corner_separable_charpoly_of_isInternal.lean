-- Prove2me | Theorems.hex_8a.hex_34.Thm_GlobalTheory_T_exists_corner_separable_charpoly_of_isInternal
-- name    : GlobalTheory.T.exists_corner_separable_charpoly_of_isInternal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:27.612978+00:00
-- url     : https://prove2.me/theorems/8a340ce2-fb8f-5230-89cb-9632c1ebe52c
-- title:
--   T: exists corner separable charpoly of is Internal
-- statement:
--   The T construction uses the exists corner separable charpoly of is Internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCornerSeparableCharpolyOfIsInternalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCornerSeparableCharpolyOfIsInternalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCornerSeparableCharpolyOfIsInternal
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_42.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCornerSeparableCharpolyOfIsInternalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_corner_separable_charpoly_of_isInternal : ∀ {K : Type} [Field K] [Infinite K] {n t : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι] (Vs : ι → Submodule K (Fin n → K)) (a : Matrix (Fin n) (Fin t) K) (b : Matrix (Fin t) (Fin n) K), DirectSum.IsInternal Vs → b * a = 1 → (∀ j, ∀ v ∈ Vs j, (a * b).mulVec v ∈ Vs j) → ∃ m : Matrix (Fin n) (Fin n) K, (∀ j, ∀ v ∈ Vs j, m.mulVec v ∈ Vs j) ∧ (b * m * a).charpoly.Separable := by sorry
