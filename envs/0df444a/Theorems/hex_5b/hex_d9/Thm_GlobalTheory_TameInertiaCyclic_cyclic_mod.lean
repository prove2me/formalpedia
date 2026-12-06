-- Prove2me | Theorems.hex_5b.hex_d9.Thm_GlobalTheory_TameInertiaCyclic_cyclic_mod
-- name    : GlobalTheory.TameInertiaCyclic.cyclic_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:38:36.043082+00:00
-- url     : https://prove2.me/theorems/5bd905ec-99cb-5ed9-9e0f-3b05ca5bd2e7
-- title:
--   Tame Inertia Cyclic: cyclic mod
-- statement:
--   The Tame Inertia Cyclic construction uses the cyclic mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L141-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L141-L192

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertiaCyclic
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.TameInertiaCyclic.cyclic_mod (K : FinExt l) {I : Type} [Group I] (j : I →* GQ l)
    (hst : ∀ g, ∀ x ∈ K.1, j g x ∈ K.1) (hfix : ∀ g, ∀ x ∈ K0 K, j g x = x)
    (H : Subgroup I) [H.Normal] [H.FiniteIndex] (hH : ∀ g, g ∈ H ↔ ∀ x ∈ K.1, j g x = x)
    (hN : ¬ l ∣ H.index) : ∃ γ : I, ∀ g : I, ∃ (n : ℕ) (u : I), u ∈ H ∧ g = γ ^ n * u := by sorry
