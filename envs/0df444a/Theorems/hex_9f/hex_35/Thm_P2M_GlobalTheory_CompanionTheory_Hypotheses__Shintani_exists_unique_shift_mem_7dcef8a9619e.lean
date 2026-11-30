-- Prove2me | Theorems.hex_9f.hex_35.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_unique_shift_mem_7dcef8a9619e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_unique_shift_mem_7dcef8a9619e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:09.896286+00:00
-- url     : https://prove2.me/theorems/9f35a1e7-b8cd-59d9-9a8d-41fcd2930a39
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists unique shift mem 7dcef8a9619e: P2 M Global Theory Companion Theory Hypotheses  Shintani exists unique shift mem 7dcef8a9619e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists unique shift mem 7dcef8a9619e construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists unique shift mem 7dcef8a9619e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L41-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L41-L71

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_unique_shift_mem_7dcef8a9619e {𝔠 𝔟 : Ideal (𝓞 F)} (hb : 𝔟 ≠ ⊥) (hl : (Ideal.absNorm 𝔠).Prime) {x v : 𝓞 F}
    (hx : x ∈ 𝔟) (hv : v ∈ 𝔟) (hv' : v ∉ 𝔠 * 𝔟) :
    ∃ e₀ < Ideal.absNorm 𝔠, ∀ e < Ideal.absNorm 𝔠, (x + (e : 𝓞 F) * v ∈ 𝔠 * 𝔟 ↔ e = e₀) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_unique_shift_mem» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_unique_shift_mem_7dcef8a9619e
