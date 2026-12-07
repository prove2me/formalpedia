-- Prove2me | Theorems.hex_d8.hex_8b.Thm_GlobalTheory_CompanionTheory_ThetaSplit_lagr_iff
-- name    : GlobalTheory.CompanionTheory.ThetaSplit.lagr_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:20.919483+00:00
-- url     : https://prove2.me/theorems/d88b12c1-af38-50e5-b780-8d74f35b5003
-- title:
--   Theta Split: lagr iff
-- statement:
--   The Theta Split construction uses the lagr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L120-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L120-L175

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_ca.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSplit
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem GlobalTheory.CompanionTheory.ThetaSplit.lagr_iff [CharZero F] {c : E →ₐ[F] E} {ξ : E} (hq : IsQuad c ξ) {JA : Matrix α α E} {JB : Matrix β β E}
    (hA : IsHerm c JA) (hB : IsHerm c JB) {ν : Type} [Fintype ν] [DecidableEq ν] {Cy : Matrix β ν E}
    (hL : IsLagr c JB Cy) (x : Matrix α β E) :
    (∃ z : Matrix α ν E, x = z * Cyᵀ) ↔ ∀ z : Matrix α ν E, symp c ξ JA JB x (z * Cyᵀ) = 0 := by sorry
