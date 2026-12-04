-- Prove2me | Theorems.hex_78.hex_87.Thm_UpperTheory_haarVol_KO_le_resCard_pow_of_congruence_le
-- name    : UpperTheory.haarVol_KO_le_resCard_pow_of_congruence_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:54:07.871386+00:00
-- url     : https://prove2.me/theorems/7887e3c0-c99c-54e0-93ca-ce0f83cb0828
-- title:
--   Upper Theory: haar Vol KO le res Card pow of congruence le
-- statement:
--   The Upper Theory construction uses the haar Vol KO le res Card pow of congruence le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HaarVolKOLeResCardPowOfCongruenceLe.lean#L11-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HaarVolKOLeResCardPowOfCongruenceLe.lean#L11-L84

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_f0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharInvertibleMatrixBallMemSubfield
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_03.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolKOLeResCardPowOfCongruenceLe
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel GlobalTheory.ConjSize
open GlobalTheory.FunObj.GivenAdm

theorem UpperTheory.haarVol_KO_le_resCard_pow_of_congruence_le :
    ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] {A : Type} [Fintype A] [DecidableEq A] {J : Subgroup (GL A k)}, IsOpen (J : Set (GL A k)) → J ≤ GlobalTheory.SplitWeil.KO k A → ∀ {ϖ : kˣ} {e : ℕ}, IsUnif ϖ → glLatCong (ϖ ^ e) (GlobalTheory.SplitFlip.stdLat k A) ≤ J → (haarVol J).real (GlobalTheory.SplitWeil.KO k A : Set (GL A k)) ≤ (resCard k : ℝ) ^ (e * Fintype.card A * Fintype.card A) := by sorry
