-- Prove2me | Theorems.hex_bf.hex_ca.Thm_GlobalTheory_CompanionTheory_ThetaSplit_hTens_eq
-- name    : GlobalTheory.CompanionTheory.ThetaSplit.hTens_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:19.974886+00:00
-- url     : https://prove2.me/theorems/bfca3c20-f9e6-5057-b1f7-0f864b60a814
-- title:
--   Theta Split: h Tens eq
-- statement:
--   The Theta Split construction uses the h Tens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L106-L118

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_ca.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPair
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
omit [DecidableEq α] [DecidableEq β]

theorem GlobalTheory.CompanionTheory.ThetaSplit.hTens_eq (c : E →ₐ[F] E) (JA : Matrix α α E) (JB : Matrix β β E) (x y : Matrix α β E) :
    hTens c JA JB x y = Matrix.trace (JAᵀ * x * JB * (y.map c)ᵀ) := by sorry
