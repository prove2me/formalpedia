-- Prove2me | Theorems.hex_b3.hex_7d.Thm_GlobalTheory_SchrPairing_schrSch_schrSch
-- name    : GlobalTheory.SchrPairing.schrSch_schrSch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:25:54.26922+00:00
-- url     : https://prove2.me/theorems/b37da593-18a5-5eea-92b3-d44291a055b7
-- title:
--   Schr Pairing: schr Sch schr Sch
-- statement:
--   The Schr Pairing construction uses the schr Sch schr Sch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L73-L83

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairing.schrSch_schrSch {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (w₀ u : V × V) (g : 𝓢(V, ℂ)) :
    schrSch hP w₀ (schrSch hP u g) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (((P w₀.1 u.2 - P u.1 w₀.2) / 2 : ℝ) : ℂ)) •
        schrSch hP (w₀ + u) g := by sorry
