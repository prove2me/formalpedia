-- Prove2me | Theorems.hex_bc.hex_ce.Thm_GlobalTheory_LocalResidue_card_residue_of_ringEquiv
-- name    : GlobalTheory.LocalResidue.card_residue_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:24:31.78546+00:00
-- url     : https://prove2.me/theorems/bcce8b43-5b22-5c85-a32e-2d5f85a1c93e
-- title:
--   Local Residue: card residue of ring Equiv
-- statement:
--   The Local Residue construction uses the card residue of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardResidueFieldOfRingEquivAdicCompletion.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardResidueFieldOfRingEquivAdicCompletion.lean#L8-L24

import Mathlib
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.LocalResidue

theorem GlobalTheory.LocalResidue.card_residue_of_ringEquiv : ∀ (F : Type) [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (φ : k ≃+* v.adicCompletion F), (∀ a, Valued.v (φ a) ≤ 1 ↔ a ∈ 𝒪[k]) → Nat.card 𝓀[k] = Ideal.absNorm v.asIdeal := by sorry
