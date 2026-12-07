-- Prove2me | Theorems.hex_8b.hex_ef.Thm_GlobalTheory_BSP_map_ne_top_of_comp
-- name    : GlobalTheory.BSP.map_ne_top_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:24.149391+00:00
-- url     : https://prove2.me/theorems/8befe2fc-93a7-5123-969e-e561a31fd24b
-- title:
--   BSP: map ne top of comp
-- statement:
--   The BSP construction uses the map ne top of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrismCoverReceivingBreuilKisin.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrismCoverReceivingBreuilKisin.lean#L56-L62

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_ba.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrismLocalizationAwayOfGeneratedStatement
import Definitions.hex_72.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverBreuilKisinCoproductInlStatement
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverOfStableMaximalMapNeTopStatement
import Definitions.hex_72.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomOfLocalizationAwayStatement
import Definitions.hex_92.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProductOrientedBoundedPrismsStatement
import Definitions.hex_34.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomOfFiniteProductComponentsStatement
import Definitions.hex_18.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomCompStatement
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvertibleIdealPrincipalOnZariskiCoverStatement
import Definitions.hex_8a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisin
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.map_ne_top_of_comp {l : ℕ} {R : Type} [CommRing R] {B Q C : Obj l R} (c : Hom B Q) (π : Hom Q C)
    (a : Hom B C) (hc : π.comp c = a) (𝔪 : Ideal B.A) (ha : 𝔪.map a.f ≠ ⊤) : 𝔪.map c.f ≠ ⊤ := by sorry
