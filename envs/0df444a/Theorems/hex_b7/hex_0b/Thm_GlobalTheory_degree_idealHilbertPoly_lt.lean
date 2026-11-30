-- Prove2me | Theorems.hex_b7.hex_0b.Thm_GlobalTheory_degree_idealHilbertPoly_lt
-- name    : GlobalTheory.degree_idealHilbertPoly_lt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T12:13:47.677282+00:00
-- url     : https://prove2.me/theorems/b70b5d84-014b-4475-b05b-02a1e375fd5b
-- title:
--   Global Theory: degree ideal Hilbert Poly lt
-- statement:
--   The Global Theory construction uses the degree ideal Hilbert Poly lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RingKrullDimQuotientAddOneOfMemMinimalPrimesSup.lean#L239-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RingKrullDimQuotientAddOneOfMemMinimalPrimesSup.lean#L239-L277

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_ae.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRingKrullDimQuotientMvPolynomialEqNat
import Definitions.hex_ee.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingCoeffNonnegOfEventuallyEvalNat
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Module
open GlobalTheory
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial DirectSum
variable {ι k : Type*} [Field k]
variable [Finite ι]

theorem GlobalTheory.degree_idealHilbertPoly_lt {I : Ideal (MvPolynomial ι k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule ι k)) {m : ℕ}
    (hm : ringKrullDim (MvPolynomial ι k ⧸ I) ≤ m) : (idealHilbertPoly I).degree < m := by sorry
