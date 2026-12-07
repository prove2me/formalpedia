-- Prove2me | Theorems.hex_5b.hex_16.Thm_P2M_GlobalTheory_CrisComparison_toB_tmul__f3855e48375f
-- name    : P2M_GlobalTheory_CrisComparison_toB_tmul__f3855e48375f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:24:20.312824+00:00
-- url     : https://prove2.me/theorems/5b168ced-5de5-5e76-97d2-ec209009e87e
-- title:
--   P2 M Global Theory Cris Comparison to B tmul  f3855e48375f: P2 M Global Theory Cris Comparison to B tmul  f3855e48375f
-- statement:
--   The P2 M Global Theory Cris Comparison to B tmul  f3855e48375f construction uses the P2 M Global Theory Cris Comparison to B tmul  f3855e48375f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBcrisComparisonFrobeniusNaturality.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBcrisComparisonFrobeniusNaturality.lean#L21-L22

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_e6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpSemilinearPairStatement
import Definitions.hex_0f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitToBFrobEisStatement
import Definitions.hex_3c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiWInclLEPowStatement
import Definitions.hex_c5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToBcrisPhiStatement
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisComparisonKisinLatticeStatement
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrisComparison

theorem P2M_GlobalTheory_CrisComparison_toB_tmul__f3855e48375f {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (o : O) (w : Ainf l) :
    toB l O (o ⊗ₜ w) = o ⊗ₜ acrisToBcris l (ainfToAcris l w) := by sorry

alias «GlobalTheory».«CrisComparison».«toB_tmul'» := P2M_GlobalTheory_CrisComparison_toB_tmul__f3855e48375f
