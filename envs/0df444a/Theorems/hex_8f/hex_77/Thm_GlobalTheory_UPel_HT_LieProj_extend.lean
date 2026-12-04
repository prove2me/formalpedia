-- Prove2me | Theorems.hex_8f.hex_77.Thm_GlobalTheory_UPel_HT_LieProj_extend
-- name    : GlobalTheory.UPel.HT.LieProj.extend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:17:10.675487+00:00
-- url     : https://prove2.me/theorems/8f7769b9-a347-52c4-8fba-1434da787243
-- title:
--   Lie Proj: extend
-- statement:
--   The Lie Proj construction uses the extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L108-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L108-L127

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj

theorem GlobalTheory.UPel.HT.LieProj.extend {K : Type} [Field K] [NumberField K] {g : ℕ} (ψ : 𝓞 K →+* Matrix (Fin g) (Fin g) ℂ) :
    ∃ Φ : K →+* Matrix (Fin g) (Fin g) ℂ, ∀ c : 𝓞 K, Φ (c : K) = ψ c := by sorry
