-- Prove2me | Theorems.hex_ae.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_HT_projSum_trace_dualInt
-- name    : GlobalTheory.CompanionTheory.Ar.HT.projSum_trace_dualInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:57:11.432232+00:00
-- url     : https://prove2.me/theorems/aefb3bfc-b161-4a0c-ad9b-88cdd115496c
-- title:
--   HT: proj Sum trace dual Int
-- statement:
--   The HT construction uses the proj Sum trace dual Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProjSumSumEmbeddingsEqTrace.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProjSumSumEmbeddingsEqTrace.lean#L31-L47

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField

theorem GlobalTheory.CompanionTheory.Ar.HT.projSum_trace_dualInt (E : Type) [Field E] [NumberField E]
    (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    Algebra.trace ℚ E (dualInt E k) = (((RingOfIntegers.basis E).repr 1 k : ℤ) : ℚ) := by sorry
