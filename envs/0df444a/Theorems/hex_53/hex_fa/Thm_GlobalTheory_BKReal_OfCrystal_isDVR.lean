-- Prove2me | Theorems.hex_53.hex_fa.Thm_GlobalTheory_BKReal_OfCrystal_isDVR
-- name    : GlobalTheory.BKReal.OfCrystal.isDVR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:01.46643+00:00
-- url     : https://prove2.me/theorems/53fa99c6-cdd3-5bd5-a46f-4e4456f391fe
-- title:
--   Of Crystal: is DVR
-- statement:
--   The Of Crystal construction uses the is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L13-L40

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal

theorem GlobalTheory.BKReal.OfCrystal.isDVR (l : ℕ) [hl : Fact l.Prime] (O K : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] [NormedField K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] :
    IsDiscreteValuationRing O := by sorry
