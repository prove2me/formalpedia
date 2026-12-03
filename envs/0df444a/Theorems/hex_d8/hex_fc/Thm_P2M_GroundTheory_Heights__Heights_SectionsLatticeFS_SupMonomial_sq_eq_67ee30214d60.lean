-- Prove2me | Theorems.hex_d8.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_sq_eq_67ee30214d60
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_sq_eq_67ee30214d60
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:34.591465+00:00
-- url     : https://prove2.me/theorems/d8fc1fb5-7cd5-59f5-aad0-6749876fb429
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial sq eq 67ee30214d60: P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial sq eq 67ee30214d60
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial sq eq 67ee30214d60 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial sq eq 67ee30214d60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L62-L69

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_7c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PSupMonomial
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
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_sq_eq_67ee30214d60 {N : ℕ} (a : Fin (N + 1) →₀ ℕ) (v : Fin (N + 1) → ℂ) :
    (‖MvPolynomial.eval v (MvPolynomial.monomial a (1 : ℂ))‖ / norm2 v ^ a.degree) ^ 2 =
      (∏ i, (‖v i‖ ^ 2) ^ a i) / (∑ i, ‖v i‖ ^ 2) ^ a.degree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«SupMonomial».«sq_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_sq_eq_67ee30214d60
