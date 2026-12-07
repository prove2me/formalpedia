-- Prove2me | Theorems.hex_5c.hex_f3.Thm_GlobalTheory_LemZ_irr
-- name    : GlobalTheory.LemZ.irr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:52.881831+00:00
-- url     : https://prove2.me/theorems/5cf3e4b7-6b98-5237-9c0d-6ea50f4ade99
-- title:
--   Lem Z: irr
-- statement:
--   The Lem Z construction uses the irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMul.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfFrobeniusDvdEisensteinPowMul.lean#L38-L40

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

theorem GlobalTheory.LemZ.irr : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (E : Polynomial (Wq l a)), E.Monic → 0 < E.natDegree →
    (∀ i < E.natDegree, (l : Wq l a) ∣ E.coeff i) → (∃ w : (Wq l a)ˣ, E.coeff 0 = (l : Wq l a) * w) →
    Irreducible (E.map (GlobalTheory.TameFrob.iota l a)) := by sorry
