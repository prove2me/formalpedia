-- Prove2me | Theorems.hex_4f.hex_91.Thm_PositivityTheory_PfBern_Props2_finrank_smoothPart_ind
-- name    : PositivityTheory.PfBern.Props2.finrank_smoothPart_ind
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:04:53.098603+00:00
-- url     : https://prove2.me/theorems/4f91997e-550b-50fc-bcac-432fbffb0495
-- title:
--   Props2: finrank smooth Part ind
-- statement:
--   The Props2 construction uses the finrank smooth Part ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/IsIrreducibleIffFinrank.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/IsIrreducibleIffFinrank.lean#L35-L58

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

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

theorem PositivityTheory.PfBern.Props2.finrank_smoothPart_ind [TopologicalSpace G] [IsTopologicalGroup G] {Z : Type} [AddCommGroup Z]
    [Module ℂ Z] (H : Subgroup G) (σ : Representation ℂ H Z) :
    Module.finrank ℂ (smoothPart (ind H σ)) = Module.finrank ℂ Z := by sorry
