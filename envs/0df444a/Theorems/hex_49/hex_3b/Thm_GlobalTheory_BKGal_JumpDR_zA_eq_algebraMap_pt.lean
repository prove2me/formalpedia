-- Prove2me | Theorems.hex_49.hex_3b.Thm_GlobalTheory_BKGal_JumpDR_zA_eq_algebraMap_pt
-- name    : GlobalTheory.BKGal.JumpDR.zA_eq_algebraMap_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:05.813607+00:00
-- url     : https://prove2.me/theorems/493b26e1-b6b0-5019-af0d-94ebb220e609
-- title:
--   Jump DR: z A eq algebra Map pt
-- statement:
--   The Jump DR construction uses the z A eq algebra Map pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZAEqAlgebraMapPt.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZAEqAlgebraMapPt.lean#L17-L22

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR

theorem GlobalTheory.BKGal.JumpDR.zA_eq_algebraMap_pt (l : ℕ) [Fact l.Prime] (z : ℤ_[l]) :
    Per.zA l z = algebraMap ℤ_[l] (Ainf l) z := by sorry
