-- Prove2me | Theorems.hex_64.hex_e5.Thm_UpperTheory_V_KernelIndexFullLattice_retractOne_surjective
-- name    : UpperTheory.V.KernelIndexFullLattice.retractOne_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:34:54.753783+00:00
-- url     : https://prove2.me/theorems/64e5d7ce-ab0d-5f8d-89d6-98d96ba09b5d
-- title:
--   Kernel Index Full Lattice: retract One surjective
-- statement:
--   The Kernel Index Full Lattice construction uses the retract One surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/Assemble.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/Assemble.lean#L26-L27

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_48.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_Assemble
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
omit [IsTotallyComplex E]

theorem UpperTheory.V.KernelIndexFullLattice.retractOne_surjective : Function.Surjective (retractOne : GA E a → G1 E a) := by sorry
