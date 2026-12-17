-- Prove2me | Theorems.hex_7e.hex_8a.Thm_GlobalTheory_T_chow_form_coordinate_substitution
-- name    : GlobalTheory.T.chow_form_coordinate_substitution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:45:02.169592+00:00
-- url     : https://prove2.me/theorems/7e8ae052-7884-54dc-afcc-6986d5b725ca
-- title:
--   T: chow form coordinate substitution
-- statement:
--   The T construction uses the chow form coordinate substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitutionStatement.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitutionStatement.lean#L27-L30

import Mathlib
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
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
import Definitions.hex_37.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitutionStatement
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

theorem GlobalTheory.T.chow_form_coordinate_substitution : ∀ (K : Type) [Field K] (N n D δ : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) (I' : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin (D + 1) × Fin N) K), N ≤ n →
    (∀ q, q ∈ I' ↔ GlobalTheory.CompHt.coordSubst (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) q ∈ I) → GlobalTheory.ChowHt.IsChowFormInt I D δ f →
    GlobalTheory.ChowHt.IsChowFormInt I' D δ (GlobalTheory.ChowHt.linSubst (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) f) := by sorry
