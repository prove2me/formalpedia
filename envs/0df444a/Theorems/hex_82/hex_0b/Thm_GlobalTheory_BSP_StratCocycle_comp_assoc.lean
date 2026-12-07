-- Prove2me | Theorems.hex_82.hex_0b.Thm_GlobalTheory_BSP_StratCocycle_comp_assoc
-- name    : GlobalTheory.BSP.StratCocycle.comp_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:58:59.515962+00:00
-- url     : https://prove2.me/theorems/820bef98-6be8-5e1a-a725-eaa57f5c8182
-- title:
--   Strat Cocycle: comp assoc
-- statement:
--   The Strat Cocycle construction uses the comp assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinComparisonUnitCocycleEveryPrism.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinComparisonUnitCocycleEveryPrism.lean#L16-L17

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_99.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentitiesStatement
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasisStatement
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrism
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StratCocycle
variable {l : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.BSP.StratCocycle.comp_assoc {P P' P'' P''' : Obj l R} (h : Hom P'' P''') (g : Hom P' P'') (f : Hom P P') :
    (h.comp g).comp f = h.comp (g.comp f) := by sorry
