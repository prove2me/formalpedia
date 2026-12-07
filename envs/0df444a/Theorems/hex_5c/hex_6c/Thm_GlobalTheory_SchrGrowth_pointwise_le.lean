-- Prove2me | Theorems.hex_5c.hex_6c.Thm_GlobalTheory_SchrGrowth_pointwise_le
-- name    : GlobalTheory.SchrGrowth.pointwise_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:58:00.092827+00:00
-- url     : https://prove2.me/theorems/5c6cb0b6-1fd3-5dd0-8f97-d4f3e407112e
-- title:
--   Schr Growth: pointwise le
-- statement:
--   The Schr Growth construction uses the pointwise le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L96-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L96-L183

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrGrowth.pointwise_le {P : V → V → ℝ} (h : IsPairing P) (N N' : ℕ) (w : V × V) (f : 𝓢(V, ℂ))
    {k m : ℕ} (hk : k ≤ N) (hm : m ≤ N') (y : V) :
    ‖y‖ ^ k * ‖iteratedFDeriv ℝ m (schrF P w ⇑f) y‖ ≤
      (2 ^ N' * (1 + 2 * Real.pi * ‖pairCLM h‖) ^ N' * 2 ^ N) * (1 + ‖w‖) ^ (N + N') *
        (Finset.Iic (N, N')).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f := by sorry
