-- Prove2me | Theorems.hex_d3.hex_0f.Thm_GlobalTheory_T_exists_openAddSubgroup_finite_points_alt
-- name    : GlobalTheory.T.exists_openAddSubgroup_finite_points_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:32:20.702571+00:00
-- url     : https://prove2.me/theorems/d30f3642-3392-52e9-a1dc-73ef24abb829
-- title:
--   T: exists open Add Subgroup finite points alt
-- statement:
--   The T construction uses the exists open Add Subgroup finite points alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsOpenAddSubgroupFinitePointsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsOpenAddSubgroupFinitePointsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOpenAddSubgroupFinitePoints
import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOpenAddSubgroupFinitePointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_openAddSubgroup_finite_points_alt : ∀ (D : D7) (V : Set (AE D)), V ∈ nhds (0 : AE D) → ∃ U : AddSubgroup (AE D), IsOpen (U : Set (AE D)) ∧ ∀ a ∈ U, infPart D a = 0 → a ∈ V := by sorry
