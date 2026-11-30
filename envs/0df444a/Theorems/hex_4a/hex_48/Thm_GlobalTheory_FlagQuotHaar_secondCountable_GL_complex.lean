-- Prove2me | Theorems.hex_4a.hex_48.Thm_GlobalTheory_FlagQuotHaar_secondCountable_GL_complex
-- name    : GlobalTheory.FlagQuotHaar.secondCountable_GL_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:05.31386+00:00
-- url     : https://prove2.me/theorems/4a4894d7-7c79-4a90-90eb-cea7a7e06860
-- title:
--   Flag Quot Haar: second Countable GL complex
-- statement:
--   The Flag Quot Haar construction uses the second Countable GL complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTransportHermitianFrameRealUnitary.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTransportHermitianFrameRealUnitary.lean#L8-L13

import Mathlib
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameRealUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume GlobalTheory.FlagQuotHaar
open scoped ENNReal
open GlobalTheory GlobalTheory.FlagQuotHaar

theorem GlobalTheory.FlagQuotHaar.secondCountable_GL_complex (r : ℕ) : SecondCountableTopology (GL (Fin r) ℂ) := by sorry
