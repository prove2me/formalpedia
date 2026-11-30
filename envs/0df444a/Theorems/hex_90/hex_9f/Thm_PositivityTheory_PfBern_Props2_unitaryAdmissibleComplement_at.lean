-- Prove2me | Theorems.hex_90.hex_9f.Thm_PositivityTheory_PfBern_Props2_unitaryAdmissibleComplement_at
-- name    : PositivityTheory.PfBern.Props2.unitaryAdmissibleComplement_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:05:01.462233+00:00
-- url     : https://prove2.me/theorems/909f6874-c560-599e-8652-6174a715566e
-- title:
--   Props2: unitary Admissible Complement at
-- statement:
--   The Props2 construction uses the unitary Admissible Complement at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L42-L72

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfBern.Props2.unitaryAdmissibleComplement_at (N : ℕ) (X : Type) [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ (GL (Fin N) k) X) (hπ : IsAdmissible π) (hu : IsUnitarisable π)
    (S : Subrepresentation π) : ∃ T : Subrepresentation π, IsCompl S.toSubmodule T.toSubmodule := by sorry
