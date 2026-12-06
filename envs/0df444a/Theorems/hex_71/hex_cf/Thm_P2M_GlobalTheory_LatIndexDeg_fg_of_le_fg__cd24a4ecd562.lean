-- Prove2me | Theorems.hex_71.hex_cf.Thm_P2M_GlobalTheory_LatIndexDeg_fg_of_le_fg__cd24a4ecd562
-- name    : P2M_GlobalTheory_LatIndexDeg_fg_of_le_fg__cd24a4ecd562
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:48.760849+00:00
-- url     : https://prove2.me/theorems/71cfbca0-5f85-5d0f-ad47-ba95cdcd20b1
-- title:
--   P2 M Global Theory Lat Index Deg fg of le fg  cd24a4ecd562: P2 M Global Theory Lat Index Deg fg of le fg  cd24a4ecd562
-- statement:
--   The P2 M Global Theory Lat Index Deg fg of le fg  cd24a4ecd562 construction uses the P2 M Global Theory Lat Index Deg fg of le fg  cd24a4ecd562 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L152-L157

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatIndexDeg
open NumberField IsDedekindDomain ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.FlatCM
open scoped nonZeroDivisors
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {m : ℕ}
omit [IsScalarTower (𝓞 K) K V]

theorem P2M_GlobalTheory_LatIndexDeg_fg_of_le_fg__cd24a4ecd562 {N L : Submodule (𝓞 K) V} (hNL : N ≤ L) (hL : L.FG) : N.FG := by sorry

alias «GlobalTheory».«LatIndexDeg».«fg_of_le_fg'» := P2M_GlobalTheory_LatIndexDeg_fg_of_le_fg__cd24a4ecd562
