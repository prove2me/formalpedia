-- Prove2me | Theorems.hex_90.hex_63.Thm_PositivityTheory_PfBern_Props2_isIrreducible_iff_finrank
-- name    : PositivityTheory.PfBern.Props2.isIrreducible_iff_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:04:55.538141+00:00
-- url     : https://prove2.me/theorems/9063c61d-f8a7-5d35-a172-918214469d95
-- title:
--   Props2: is Irreducible iff finrank
-- statement:
--   The Props2 construction uses the is Irreducible iff finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/IsIrreducibleIffFinrank.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/IsIrreducibleIffFinrank.lean#L29-L33

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {G X : Type} [Group G] [Subsingleton G] [AddCommGroup X] [Module ℂ X]

theorem PositivityTheory.PfBern.Props2.isIrreducible_iff_finrank (ρ : Representation ℂ G X) :
    ρ.IsIrreducible ↔ Module.finrank ℂ X = 1 := by sorry
