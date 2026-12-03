-- Prove2me | Theorems.hex_b4.hex_78.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_monomialBasisGrading_apply_b58eb74d8a12
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_monomialBasisGrading_apply_b58eb74d8a12
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:36.536715+00:00
-- url     : https://prove2.me/theorems/b47890c8-dad6-50ef-93b2-3da5847bd277
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS monomial Basis Grading apply b58eb74d8a12: P2 M Ground Theory Heights  Heights Sections Lattice FS monomial Basis Grading apply b58eb74d8a12
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS monomial Basis Grading apply b58eb74d8a12 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS monomial Basis Grading apply b58eb74d8a12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PMonomialBasis.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PMonomialBasis.lean#L29-L39

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_5e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_monomialBasisGrading_apply_b58eb74d8a12 (A : Type u) [CommRing A] (N n : ℕ)
    (a : {a : Fin (N + 1) →₀ ℕ // a.degree = n}) :
    (monomialBasisGrading A N n a : MvPolynomial (Fin (N + 1)) A) = MvPolynomial.monomial a.1 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«monomialBasisGrading_apply» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_monomialBasisGrading_apply_b58eb74d8a12
