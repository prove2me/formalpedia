-- Prove2me | Theorems.hex_c9.hex_1a.Thm_UpperTheory_V_KernelIndexFullLattice_exists_split
-- name    : UpperTheory.V.KernelIndexFullLattice.exists_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:35:09.10173+00:00
-- url     : https://prove2.me/theorems/c91a8557-245f-5425-ba20-b15970ae71ab
-- title:
--   Kernel Index Full Lattice: exists split
-- statement:
--   The Kernel Index Full Lattice construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/Assemble.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/Assemble.lean#L12-L23

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_48.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_Assemble
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory UpperTheory.V UpperTheory.V.KernelIndexFullLattice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem UpperTheory.V.KernelIndexFullLattice.exists_split (h : SplitEq) (s : {r : ℝ // 0 < r}) :
    ∃ t : ℝ, Reduction.centralSection E a s = splitCentre E a t := by sorry
