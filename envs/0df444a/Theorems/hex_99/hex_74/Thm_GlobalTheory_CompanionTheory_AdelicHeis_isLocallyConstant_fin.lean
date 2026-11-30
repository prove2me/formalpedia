-- Prove2me | Theorems.hex_99.hex_74.Thm_GlobalTheory_CompanionTheory_AdelicHeis_isLocallyConstant_fin
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.isLocallyConstant_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:28.787961+00:00
-- url     : https://prove2.me/theorems/99747dc3-3b56-59e8-bd23-1722f431a434
-- title:
--   Adelic Heis: is Locally Constant fin
-- statement:
--   The Adelic Heis construction uses the is Locally Constant fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L93-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L93-L110

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdelicHeis.isLocallyConstant_fin (ψ : AddChar (FiniteAdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ) (hn : ∀ x, ‖ψ x‖ = 1) :
    IsLocallyConstant ψ := by sorry
