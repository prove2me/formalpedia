-- Prove2me | Theorems.hex_a6.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_smul_one_e8b8231228ff
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_smul_one_e8b8231228ff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:51.687813+00:00
-- url     : https://prove2.me/theorems/a6c7726c-935e-5ca0-ba76-9b81892217e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act C smul one e8b8231228ff: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act C smul one e8b8231228
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act C smul one e8b8231228ff construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act C smul one e8b8231228ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L42-L47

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_smul_one_e8b8231228ff [DecidableEq J] (q : ℚ) (z : J → ℂ) :
    matActC (q • (1 : Matrix J J ℚ)) z = (q : ℂ) • z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«matActC_smul_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_smul_one_e8b8231228ff
