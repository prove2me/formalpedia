-- Prove2me | Theorems.hex_d8.hex_75.Thm_GlobalTheory_MemLoc_frob_laws
-- name    : GlobalTheory.MemLoc.frob_laws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:26.831145+00:00
-- url     : https://prove2.me/theorems/d875a9a5-f3a2-542d-99b6-5cd5f23d7918
-- title:
--   Mem Loc: frob laws
-- statement:
--   The Mem Loc construction uses the frob laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResEqIff.lean#L201-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResEqIff.lean#L201-L249

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc FrobLaws

theorem GlobalTheory.MemLoc.frob_laws (l : ℕ) [hl : Fact l.Prime] (σ : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l))
    (hσ : ∀ (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ), 0 < m → ¬ l ∣ m → c ^ m = 1 → σ c = c ^ l) :
    (∀ x : ↥(MaximalUnramifiedExtension l), ‖(x : Om l)‖ ≤ 1 → ‖((σ x : ↥(MaximalUnramifiedExtension l)) : Om l) - (x : Om l) ^ l‖ < 1) ∧
    (∀ (K : FinExt l) (x : ↥(MaximalUnramifiedExtension l)), (x : Om l) ∈ K.1 → ((σ x : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1) ∧
    (∀ x : ↥(MaximalUnramifiedExtension l), σ x = x → ∃ c : ℚ_[l], algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) c = x) := by sorry
