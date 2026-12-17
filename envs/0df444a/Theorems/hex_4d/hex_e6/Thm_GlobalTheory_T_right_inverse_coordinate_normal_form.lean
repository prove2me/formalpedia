-- Prove2me | Theorems.hex_4d.hex_e6.Thm_GlobalTheory_T_right_inverse_coordinate_normal_form
-- name    : GlobalTheory.T.right_inverse_coordinate_normal_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:35:16.477371+00:00
-- url     : https://prove2.me/theorems/4de6c61f-70a4-5da2-b27a-16c9be9087e2
-- title:
--   T: right inverse coordinate normal form
-- statement:
--   The T construction uses the right inverse coordinate normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInverseCoordinateNormalFormStatement.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInverseCoordinateNormalFormStatement.lean#L27-L29

import Mathlib
import Definitions.hex_50.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm
import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsSumPos
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterShiftLeOfBase
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousRenameCastLE
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_39.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugateEmbeddingEqConjMulUnitary
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_78.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChowHt GlobalTheory.CompHt
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.right_inverse_coordinate_normal_form : ∀ (K : Type) [Field K] (N n : ℕ) (g : Matrix (Fin N) (Fin n) K) (c : Matrix (Fin n) (Fin N) K), g * c = 1 →
    N ≤ n ∧ ∃ M P : Matrix (Fin n) (Fin n) K, M * P = 1 ∧ P * M = 1 ∧ g * M = (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) := by sorry
