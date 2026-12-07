-- Prove2me | Theorems.hex_7a.hex_44.Thm_P2M_GlobalTheory_CrysStrat_mulVec_single_one__427814f1a4f4
-- name    : P2M_GlobalTheory_CrysStrat_mulVec_single_one__427814f1a4f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:22.756342+00:00
-- url     : https://prove2.me/theorems/7a442069-8b54-5347-bc7c-2195e592ea95
-- title:
--   P2 M Global Theory Crys Strat mul Vec single one  427814f1a4f4: P2 M Global Theory Crys Strat mul Vec single one  427814f1a4f4
-- statement:
--   The P2 M Global Theory Crys Strat mul Vec single one  427814f1a4f4 construction uses the P2 M Global Theory Crys Strat mul Vec single one  427814f1a4f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralCrystalStratificationMatrix.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralCrystalStratificationMatrix.lean#L30-L32

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_56.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePrismsStatement
import Definitions.hex_85.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCrystalCoordinatesStatement
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystalCoordinatesOverBreuilKisinStatement
import Definitions.hex_15.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePhiModuleMapExistsStatement
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalCoordinatesConstantCoeffEqStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalFrobeniusBreuilKisinCoordinatesStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCrystalCoordCoeffMemStatement
import Definitions.hex_48.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCrystalStratificationMatrix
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
open GlobalTheory GlobalTheory.CrysStrat

theorem P2M_GlobalTheory_CrysStrat_mulVec_single_one__427814f1a4f4 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (j i : ι) :
    (M *ᵥ Pi.single j 1) i = M i j := by sorry

alias «GlobalTheory».«CrysStrat».«mulVec_single_one'» := P2M_GlobalTheory_CrysStrat_mulVec_single_one__427814f1a4f4
