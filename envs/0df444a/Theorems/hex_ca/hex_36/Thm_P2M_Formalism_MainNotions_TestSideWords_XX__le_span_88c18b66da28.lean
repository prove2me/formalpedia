-- Prove2me | Theorems.hex_ca.hex_36.Thm_P2M_Formalism_MainNotions_TestSideWords_XX__le_span_88c18b66da28
-- name    : P2M_Formalism_MainNotions_TestSideWords_XX__le_span_88c18b66da28
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:34:31.667379+00:00
-- url     : https://prove2.me/theorems/ca36b316-ef01-5f93-aea0-001838ea5fbc
-- title:
--   P2 M Formalism Main Notions Test Side Words XX  le span 88c18b66da28: P2 M Formalism Main Notions Test Side Words XX  le span 88c18b66da28
-- statement:
--   The P2 M Formalism Main Notions Test Side Words XX  le span 88c18b66da28 construction uses the P2 M Formalism Main Notions Test Side Words XX  le span 88c18b66da28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aGeneratorProducts.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aGeneratorProducts.lean#L24-L27

import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem P2M_Formalism_MainNotions_TestSideWords_XX__le_span_88c18b66da28 (O : Type) [CommRing O] (r K : ℕ) [NeZero r] [NeZero K] {n' : ℕ} [NeZero n'] (F : Frames n' r)
    (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ) {x : SegRing O r K} (hx : x ∈ XX' O r K F j m th o) :
    x ∈ Submodule.span O (pairSet O r K F j m th) := by sorry

alias «Formalism».«MainNotions».«TestSideWords».«XX'_le_span» := P2M_Formalism_MainNotions_TestSideWords_XX__le_span_88c18b66da28
