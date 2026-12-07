-- Prove2me | Theorems.hex_98.hex_0c.Thm_GlobalTheory_TaylorShift_frobeniusTwoVariablePowerSeries_X
-- name    : GlobalTheory.TaylorShift.frobeniusTwoVariablePowerSeries_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:13.822405+00:00
-- url     : https://prove2.me/theorems/980c7a2b-fa1d-5f79-9288-38e65df712e0
-- title:
--   Taylor Shift: frobenius Two Variable Power Series X
-- statement:
--   The Taylor Shift construction uses the frobenius Two Variable Power Series X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L131-L133

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTaylorShiftFrobeniusTwoVariableCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TaylorShift
attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries
variable {K : Type} [NormedField K] (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.TaylorShift.frobeniusTwoVariablePowerSeries_X : frob2 l (X : K⟦X⟧⟦X⟧) = frobW l := by sorry
