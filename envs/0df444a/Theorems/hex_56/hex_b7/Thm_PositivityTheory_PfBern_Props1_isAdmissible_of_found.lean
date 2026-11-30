-- Prove2me | Theorems.hex_56.hex_b7.Thm_PositivityTheory_PfBern_Props1_isAdmissible_of_found
-- name    : PositivityTheory.PfBern.Props1.isAdmissible_of_found
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:04:47.140111+00:00
-- url     : https://prove2.me/theorems/56b7ddfe-fd24-5041-81b8-a3a8e1186676
-- title:
--   Props1: is Admissible of found
-- statement:
--   The Props1 construction uses the is Admissible of found property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/IrrAdm.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/IrrAdm.lean#L24-L28

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
open PositivityTheory.PfBern.Assembly
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.PfBern.Props1.isAdmissible_of_found {ρ : Representation ℂ G V} (h : GroundTheory.Automorphic.IsAdmissible ρ) :
    GlobalTheory.PRep.IsAdmissible ρ := by sorry
