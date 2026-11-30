-- Prove2me | Theorems.hex_62.hex_4a.Thm_GlobalTheory_ZetaDenom_isRayL_of_coprime_iff
-- name    : GlobalTheory.ZetaDenom.isRayL_of_coprime_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:40.016905+00:00
-- url     : https://prove2.me/theorems/624a5c66-84be-5514-ba32-0d1e7053d46a
-- title:
--   Zeta Denom: is Ray L of coprime iff
-- statement:
--   The Zeta Denom construction uses the is Ray L of coprime iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenominatorsCMFieldOfSiegelKlingenDel.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenominatorsCMFieldOfSiegelKlingenDel.lean#L53-L56

import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_52.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesMinPadicValBoundStatement
import Definitions.hex_40.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLeStatement
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionMulPrimeWideIndicatorStatement
import Definitions.hex_7d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIffStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquivStatement
import Definitions.hex_1c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatInPadicIntegersOfTwistedDifferenceStatement
import Definitions.hex_96.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorExponentLeOfIntegralStatement
import Definitions.hex_f7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormulaStatement
import Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
import Definitions.hex_00.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorsCMFieldOfSiegelKlingenDel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ZetaDenom

theorem GlobalTheory.ZetaDenom.isRayL_of_coprime_iff {F : Type} [Field F] [NumberField F] {𝔣 𝔤 : Ideal (𝓞 F)}
    (h : ∀ I, CoprimeTo F 𝔣 I ↔ CoprimeTo F 𝔤 I) {ε : Ideal (𝓞 F) → ℚ} {L : ℂ → ℂ} (hL : IsRayL 𝔣 ε L) : IsRayL 𝔤 ε L := by sorry
