-- Prove2me | Theorems.hex_b3.hex_af.Thm_GlobalTheory_SchrPairing_tendsto_schrSch_zero
-- name    : GlobalTheory.SchrPairing.tendsto_schrSch_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:25:52.950876+00:00
-- url     : https://prove2.me/theorems/b3afd090-c80a-5974-beaf-467add205b7c
-- title:
--   Schr Pairing: tendsto schr Sch zero
-- statement:
--   The Schr Pairing construction uses the tendsto schr Sch zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L26-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerActionContinuous.lean#L26-L71

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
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

theorem GlobalTheory.SchrPairing.tendsto_schrSch_zero {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (g : 𝓢(V, ℂ)) :
    Tendsto (fun u : V × V => schrSch hP u g) (𝓝 0) (𝓝 g) := by sorry
