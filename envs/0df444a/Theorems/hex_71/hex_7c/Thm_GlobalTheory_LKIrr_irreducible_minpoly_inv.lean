-- Prove2me | Theorems.hex_71.hex_7c.Thm_GlobalTheory_LKIrr_irreducible_minpoly_inv
-- name    : GlobalTheory.LKIrr.irreducible_minpoly_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:22:41.673522+00:00
-- url     : https://prove2.me/theorems/717c1898-1f93-5895-a8c4-61f913f93f8c
-- title:
--   LKIrr: irreducible minpoly inv
-- statement:
--   The LKIrr construction uses the irreducible minpoly inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClassesFixedGammaIrr.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClassesFixedGammaIrr.lean#L24-L52

import Mathlib
import Definitions.hex_8d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairOfC
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_d2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenvectorOfMinpolyRootHermitianPsiStatement
import Definitions.hex_bc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormSqOfSimilitudeHermitianSignatureStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegralStatement
import Definitions.hex_71.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePolynomialsBoundedDenom
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_e7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedDenominatorsNonzeroTerms
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteBadPlacesPairs
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKIrr
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKIrr.irreducible_minpoly_inv (G : HTGroup p) (γ : G.Cˣ) (hirr : Irreducible (minpoly G.F (γ : G.C))) :
    Irreducible (minpoly G.F ((γ⁻¹ : G.Cˣ) : G.C)) := by sorry
