-- Prove2me | Theorems.hex_88.hex_90.Thm_GlobalTheory_LemZ_weier
-- name    : GlobalTheory.LemZ.weier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:58.11826+00:00
-- url     : https://prove2.me/theorems/88903aa2-a384-5a9b-b0b2-259285ca8b55
-- title:
--   Lem Z: weier
-- statement:
--   The Lem Z construction uses the weier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMul.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMul.lean#L21-L23

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassPreparationWittOfTiltFiniteFieldStatement
import Definitions.hex_71.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpandMapDvdOfBreuilKisinFrobeniusDvdStatement
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroNeZeroOfWittFrobeniusExpandDvdStatement
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivExtendingWittTiltFrobeniusStatement
import Definitions.hex_50.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfIsRootDistinguishedWittPolynomialStatement
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleMapUnramifiedWittToFractionFieldOfEisStatement
import Definitions.hex_09.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqOfIsRootMinpolyUnramifiedRootsOfUnityFieldStatement
import Definitions.hex_55.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfRootsContainLthRootsConjugatesStatement
import Definitions.hex_8d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfFrobeniusDvdEisensteinPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LemZ

theorem GlobalTheory.LemZ.weier : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (g : (Wq l a)⟦X⟧), ¬ (l : (Wq l a)⟦X⟧) ∣ g →
    ∃ (P : Polynomial (Wq l a)) (U : (Wq l a)⟦X⟧), IsUnit U ∧ P.Monic ∧
      (∀ i < P.natDegree, (l : Wq l a) ∣ P.coeff i) ∧ g = U * (P : (Wq l a)⟦X⟧) := by sorry
