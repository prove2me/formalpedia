-- Prove2me | Theorems.hex_8c.hex_ea.Thm_GlobalTheory_PMon_FromMat_deRhamPotSemistable_of_matThm
-- name    : GlobalTheory.PMon.FromMat.deRhamPotSemistable_of_matThm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:49:44.407907+00:00
-- url     : https://prove2.me/theorems/8ceaeb43-b24a-5994-ad84-93da58a913c1
-- title:
--   From Mat: de Rham Pot Semistable of mat Thm
-- statement:
--   The From Mat construction uses the de Rham Pot Semistable of mat Thm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPotSemistableOfMatrixMonodromy.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPotSemistableOfMatrixMonodromy.lean#L40-L69

import Mathlib
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvertibleDeRhamPeriodMatrixOfIsDRStatement
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement
import Definitions.hex_a8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotentiallySemistableOfSemistableRestrictStatement
import Definitions.hex_45.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPotSemistableOfMatrixMonodromy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FromMat
open GlobalTheory.PMon.Inhab

theorem GlobalTheory.PMon.FromMat.deRhamPotSemistable_of_matThm : MatThm → GlobalTheory.Published.DeRhamPotSemistable := by sorry
