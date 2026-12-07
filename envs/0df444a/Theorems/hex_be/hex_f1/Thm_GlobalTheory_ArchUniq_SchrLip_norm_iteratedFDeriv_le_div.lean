-- Prove2me | Theorems.hex_be.hex_f1.Thm_GlobalTheory_ArchUniq_SchrLip_norm_iteratedFDeriv_le_div
-- name    : GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_le_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:50.945221+00:00
-- url     : https://prove2.me/theorems/bef1efa6-071e-5f42-b5bb-c81bbac1ccc4
-- title:
--   Schr Lip: norm iterated FDeriv le div
-- statement:
--   The Schr Lip construction uses the norm iterated FDeriv le div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L33-L37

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

theorem GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_le_div (h : 𝓢(V, ℂ)) (k m : ℕ) (z : V) :
    ‖iteratedFDeriv ℝ m h z‖ ≤
      2 ^ k * (Finset.Iic (k, m)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2) h / (1 + ‖z‖) ^ k := by sorry
