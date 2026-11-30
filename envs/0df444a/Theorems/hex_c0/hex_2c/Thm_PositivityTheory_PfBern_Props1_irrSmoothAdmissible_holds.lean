-- Prove2me | Theorems.hex_c0.hex_2c.Thm_PositivityTheory_PfBern_Props1_irrSmoothAdmissible_holds
-- name    : PositivityTheory.PfBern.Props1.irrSmoothAdmissible_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:28.276171+00:00
-- url     : https://prove2.me/theorems/c02c53fb-28c3-564f-9b47-0632947fb6c0
-- title:
--   Props1: irr Smooth Admissible holds
-- statement:
--   The Props1 construction uses the irr Smooth Admissible holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/IrrAdm.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/IrrAdm.lean#L32-L36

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

theorem PositivityTheory.PfBern.Props1.irrSmoothAdmissible_holds : IrrSmoothAdmissible := by sorry
