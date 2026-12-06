-- Prove2me | Theorems.hex_6a.hex_57.Thm_P2M_GlobalTheory_LKCx_FiniteClassIntegralRoots_integral_of_term_ne_zero__16e24076f3d7
-- name    : P2M_GlobalTheory_LKCx_FiniteClassIntegralRoots_integral_of_term_ne_zero__16e24076f3d7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:15:55.98785+00:00
-- url     : https://prove2.me/theorems/6a5748f2-5fbb-5e19-b214-ed2d4d4115b1
-- title:
--   P2 M Global Theory LKCx Finite Class Integral Roots integral of term ne zero  16e24076f3d7: P2 M Global Theory LKCx Finite Class Integral Roots integral of term ne zero  16e24076f3d7
-- statement:
--   The P2 M Global Theory LKCx Finite Class Integral Roots integral of term ne zero  16e24076f3d7 construction uses the P2 M Global Theory LKCx Finite Class Integral Roots integral of term ne zero  16e24076f3d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMarkedPairClassesDegreeOneTermNeZero.lean#L125-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMarkedPairClassesDegreeOneTermNeZero.lean#L125-L202

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSmulOfCharpolyCoeffMulIntStatement
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompactStatement
import Definitions.hex_46.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayPStatement
import Definitions.hex_3f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBoundsStatement
import Definitions.hex_b7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRootsStatement
import Definitions.hex_55.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenBoundCombinePadicPrimeToPStatement
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_d2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenvectorOfMinpolyRootHermitianPsiStatement
import Definitions.hex_bc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormSqOfSimilitudeHermitianSignatureStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegralStatement
import Definitions.hex_71.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePolynomialsBoundedDenom
import Definitions.hex_9f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKottwitzClassesPerMinpolyAEqOneStatement
import Definitions.hex_01.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZero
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
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.FiniteClassIntegralRoots

theorem P2M_GlobalTheory_LKCx_FiniteClassIntegralRoots_integral_of_term_ne_zero__16e24076f3d7 : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), 0 < r → IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ → ∃ N : ℕ, 0 < N ∧ ∀ P : Pair G, (∃ μ, P.Mark μ) → P.term L.K.toSubgroup f r K φ ≠ 0 → IsIntegral ℤ ((N : ℤ) • (P.γ : G.C)) ∧ IsIntegral ℤ ((N : ℤ) • ((P.γ⁻¹ : G.Cˣ) : G.C)) := by sorry

alias «GlobalTheory».«LKCx».«FiniteClassIntegralRoots».«integral_of_term_ne_zero'» := P2M_GlobalTheory_LKCx_FiniteClassIntegralRoots_integral_of_term_ne_zero__16e24076f3d7
