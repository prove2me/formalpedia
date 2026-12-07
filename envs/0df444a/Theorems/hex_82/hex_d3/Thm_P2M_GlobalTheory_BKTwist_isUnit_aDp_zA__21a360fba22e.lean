-- Prove2me | Theorems.hex_82.hex_d3.Thm_P2M_GlobalTheory_BKTwist_isUnit_aDp_zA__21a360fba22e
-- name    : P2M_GlobalTheory_BKTwist_isUnit_aDp_zA__21a360fba22e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:49:18.551391+00:00
-- url     : https://prove2.me/theorems/82d32cd6-d2ab-5052-9e12-941dcbd102d9
-- title:
--   P2 M Global Theory BKTwist is Unit a Dp z A  21a360fba22e: P2 M Global Theory BKTwist is Unit a Dp z A  21a360fba22e
-- statement:
--   The P2 M Global Theory BKTwist is Unit a Dp z A  21a360fba22e construction uses the P2 M Global Theory BKTwist is Unit a Dp z A  21a360fba22e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwistedModificationAtE.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwistedModificationAtE.lean#L42-L44

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsModificationOfFiltration
import Definitions.hex_30.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFacts
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_33.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedModificationAtE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKTwist
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_BKTwist_isUnit_aDp_zA__21a360fba22e {y : ℤ_[l]} (hy : y ≠ 0) : IsUnit (aDp l (Per.zA l y)) := by sorry

alias «GlobalTheory».«BKTwist».«isUnit_aDp_zA'» := P2M_GlobalTheory_BKTwist_isUnit_aDp_zA__21a360fba22e
