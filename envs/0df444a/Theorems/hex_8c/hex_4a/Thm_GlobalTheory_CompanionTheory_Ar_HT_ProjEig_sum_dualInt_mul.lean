-- Prove2me | Theorems.hex_8c.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_sum_dualInt_mul
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ProjEig.sum_dualInt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:06:10.042859+00:00
-- url     : https://prove2.me/theorems/8c4aae89-70f6-4b51-b950-9900ec0b9d30
-- title:
--   Proj Eig: sum dual Int mul
-- statement:
--   The Proj Eig construction uses the sum dual Int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L44-L53

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ProjEig
open Module NumberField
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.ProjEig.sum_dualInt_mul :
    ∑ k, dualInt E k * ((RingOfIntegers.basis E k : 𝓞 E) : E) = 1 := by sorry
