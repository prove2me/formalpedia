-- Prove2me | Theorems.hex_9d.hex_08.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:34.351148+00:00
-- url     : https://prove2.me/theorems/9d080220-6b67-500a-ac14-bb88ad7f0e84
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial exists eq 8522fda94fce: P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial exists eq 8522fda94fce
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial exists eq 8522fda94fce construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Sup Monomial exists eq 8522fda94fce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L89-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PSupMonomial.lean#L89-L118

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce {N : ℕ} (a : Fin (N + 1) →₀ ℕ) :
    ∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧
      ‖MvPolynomial.eval v (MvPolynomial.monomial a (1 : ℂ))‖ / norm2 v ^ a.degree =
        √((∏ i, ((a i : ℝ) ^ a i)) / (a.degree : ℝ) ^ a.degree) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«SupMonomial».«exists_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce
