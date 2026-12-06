-- Prove2me | Theorems.hex_b1.hex_83.Thm_GlobalTheory_SchrPairing_coe_schrSch
-- name    : GlobalTheory.SchrPairing.coe_schrSch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:42.166454+00:00
-- url     : https://prove2.me/theorems/b1833273-af60-519d-9c15-b9bb622fa350
-- title:
--   Schr Pairing: coe schr Sch
-- statement:
--   The Schr Pairing construction uses the coe schr Sch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRApply.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRApply.lean#L25-L35

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairing.coe_schrSch {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (w : V × V) (f : 𝓢(V, ℂ)) :
    ⇑(schrSch hP w f) = GlobalTheory.ArchUniq.schrF P w ⇑f := by sorry
