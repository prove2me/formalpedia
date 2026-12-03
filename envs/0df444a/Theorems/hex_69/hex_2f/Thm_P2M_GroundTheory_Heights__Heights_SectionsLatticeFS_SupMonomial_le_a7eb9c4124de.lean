-- Prove2me | Theorems.hex_69.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:35.781509+00:00
-- url     : https://prove2.me/theorems/692f4f15-0e03-5021-958a-d790fe9df2a5
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial le a7eb9c4124de: P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial le a7eb9c4124de
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial le a7eb9c4124de construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial le a7eb9c4124de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L71-L87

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de {N : ℕ} (a : Fin (N + 1) →₀ ℕ) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    ‖MvPolynomial.eval v (MvPolynomial.monomial a (1 : ℂ))‖ / norm2 v ^ a.degree ≤
      √((∏ i, ((a i : ℝ) ^ a i)) / (a.degree : ℝ) ^ a.degree) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«SupMonomial».«le» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de
