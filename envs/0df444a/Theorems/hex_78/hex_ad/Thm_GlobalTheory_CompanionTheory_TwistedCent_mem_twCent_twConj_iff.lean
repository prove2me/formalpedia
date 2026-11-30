-- Prove2me | Theorems.hex_78.hex_ad.Thm_GlobalTheory_CompanionTheory_TwistedCent_mem_twCent_twConj_iff
-- name    : GlobalTheory.CompanionTheory.TwistedCent.mem_twCent_twConj_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:28:47.010902+00:00
-- url     : https://prove2.me/theorems/78adce71-0946-4f35-8391-ba04604f0d7c
-- title:
--   Twisted Cent: mem tw Cent tw Conj iff
-- statement:
--   The Twisted Cent construction uses the mem tw Cent tw Conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeThirdProperty.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeThirdProperty.lean#L8-L21

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_77.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeThirdProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedCent
open PositivityTheory.Rg.Tf.Loc

theorem GlobalTheory.CompanionTheory.TwistedCent.mem_twCent_twConj_iff {G : Type} [Group G] (θ : Monoid.End G) (g δ x : G) :
    x ∈ twCent θ (twConj θ g δ) ↔ g * x * g⁻¹ ∈ twCent θ δ := by sorry
