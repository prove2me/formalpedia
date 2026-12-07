-- Prove2me | Theorems.hex_a8.hex_a7.Thm_GlobalTheory_T_conj_mem_inertia_of_mem
-- name    : GlobalTheory.T.conj_mem_inertia_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:42.974375+00:00
-- url     : https://prove2.me/theorems/a8a7c6a1-a303-5919-8595-ba57457bfe00
-- title:
--   T: conj mem inertia of mem
-- statement:
--   The T construction uses the conj mem inertia of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaConjMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaConjMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMem
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKGal GlobalTheory.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_mem_inertia_of_mem : ∀ (l : ℕ) [Fact l.Prime] (g τ : Gl l), g ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) → τ⁻¹ * g * τ ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) := by sorry
