-- Prove2me | Theorems.hex_56.hex_a7.Thm_GlobalTheory_CompanionTheory_ThetaMember_exists_dbl_elem
-- name    : GlobalTheory.CompanionTheory.ThetaMember.exists_dbl_elem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:10.85251+00:00
-- url     : https://prove2.me/theorems/56a7c5e0-ab49-5a3c-9bcf-22631f47a0ec
-- title:
--   Theta Member: exists dbl elem
-- statement:
--   The Theta Member construction uses the exists dbl elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumTensorProduct.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumTensorProduct.lean#L23-L34

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_d4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularityStatement
import Definitions.hex_8e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPairStatement
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumTensorProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaMember
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.CompanionTheory.ThetaMember.exists_dbl_elem {J : Matrix β β E} (g : UG c J) : ∃ gd : UG c (dbl J),
    ((gd : GL (β ⊕ β) E) : Matrix (β ⊕ β) (β ⊕ β) E) = fromBlocks ((g : GL β E) : Matrix β β E) 0 0 1 := by sorry
