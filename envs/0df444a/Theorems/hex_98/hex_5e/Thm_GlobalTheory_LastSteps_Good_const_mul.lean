-- Prove2me | Theorems.hex_98.hex_5e.Thm_GlobalTheory_LastSteps_Good_const_mul
-- name    : GlobalTheory.LastSteps.Good.const_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:45:36.461372+00:00
-- url     : https://prove2.me/theorems/985eb763-1e7a-53fb-b487-1b520c5a7b13
-- title:
--   Good: const mul
-- statement:
--   The Good construction uses the const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L164-L168

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)} {V W U : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup U] [Module E U]

theorem GlobalTheory.LastSteps.Good.const_mul {H : Set V} {Φ : V → K} (h : Good P H Φ) {c : K} (hc : c ∈ Zmu K (qOf P)) :
    Good P H fun x => c * Φ x := by sorry
