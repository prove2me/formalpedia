-- Prove2me | Theorems.hex_5f.hex_03.Thm_GlobalTheory_ArchUniq_SchrLip_seminorm_schrF_sub_le
-- name    : GlobalTheory.ArchUniq.SchrLip.seminorm_schrF_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:21:19.393617+00:00
-- url     : https://prove2.me/theorems/5f036473-8c72-5530-858f-60beae84e36f
-- title:
--   Schr Lip: seminorm schr F sub le
-- statement:
--   The Schr Lip construction uses the seminorm schr F sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L183-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L183-L267

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.seminorm_schrF_sub_le {P : V → V → ℝ} (hP : IsPairing P) (u : V × V) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ h g : 𝓢(V, ℂ), ⇑g = schrF P (t • u) ⇑h →
      SchwartzMap.seminorm ℂ k m (g - h) ≤
        C * |t| * (Finset.Iic (k + 1, m + 1)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2) h := by sorry
