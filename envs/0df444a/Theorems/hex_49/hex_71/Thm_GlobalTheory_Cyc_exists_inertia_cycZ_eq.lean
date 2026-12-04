-- Prove2me | Theorems.hex_49.hex_71.Thm_GlobalTheory_Cyc_exists_inertia_cycZ_eq
-- name    : GlobalTheory.Cyc.exists_inertia_cycZ_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:41:59.970734+00:00
-- url     : https://prove2.me/theorems/49710b83-43ed-5fc4-97aa-0cfb5adfca78
-- title:
--   Cyc: exists inertia cyc Z eq
-- statement:
--   The Cyc construction uses the exists inertia cyc Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInertiaCycZEq.lean#L27-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInertiaCycZEq.lean#L27-L55

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_14.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaCycZEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.Cyc

theorem GlobalTheory.Cyc.exists_inertia_cycZ_eq : ∀ (l : ℕ) [Fact l.Prime] (u : ℤ_[l]ˣ), ∃ σ : GQ l, (∀ x ∈ MaximalUnramifiedExtension l, σ x = x) ∧ cycZ (F := ℚ_[l]) (Ω := Om l) l σ = u := by sorry
