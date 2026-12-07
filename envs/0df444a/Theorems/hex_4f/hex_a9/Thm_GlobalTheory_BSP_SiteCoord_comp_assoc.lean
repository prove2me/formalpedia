-- Prove2me | Theorems.hex_4f.hex_a9.Thm_GlobalTheory_BSP_SiteCoord_comp_assoc
-- name    : GlobalTheory.BSP.SiteCoord.comp_assoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:47:48.021995+00:00
-- url     : https://prove2.me/theorems/4fa9f1c5-758b-54a9-8b0d-ba4a2e95e883
-- title:
--   Site Coord: comp assoc
-- statement:
--   The Site Coord construction uses the comp assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedCoordinatesOfPrismCover.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedCoordinatesOfPrismCover.lean#L15-L16

import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushoutStatement
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_a6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCoordinatesOfPrismCover
import Theorems.hex_c2.hex_08.Thm_GlobalTheory_BSP_CoverBC_comp_assoc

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SiteCoord
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ}

theorem GlobalTheory.BSP.SiteCoord.comp_assoc {R : Type} [CommRing R] {P₁ P₂ P₃ P₄ : Obj l R} (a : Hom P₃ P₄) (b : Hom P₂ P₃)
    (c : Hom P₁ P₂) : (a.comp b).comp c = a.comp (b.comp c) := by sorry
