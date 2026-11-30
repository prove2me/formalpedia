-- Prove2me | Theorems.hex_92.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:53.667295+00:00
-- url     : https://prove2.me/theorems/92e40242-cb3c-5d31-a3d3-137581f2401a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mul 412e6732d6b9: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mul 412e6732d6b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mul 412e6732d6b9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mul 412e6732d6b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L19-L22

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9 (A A' : Matrix J J ℚ) (x : J → Ω) : matAct A (matAct A' x) = matAct (A * A') x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«matAct_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mul_412e6732d6b9
