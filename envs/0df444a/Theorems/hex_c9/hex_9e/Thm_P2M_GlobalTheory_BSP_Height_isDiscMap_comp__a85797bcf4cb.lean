-- Prove2me | Theorems.hex_c9.hex_9e.Thm_P2M_GlobalTheory_BSP_Height_isDiscMap_comp__a85797bcf4cb
-- name    : P2M_GlobalTheory_BSP_Height_isDiscMap_comp__a85797bcf4cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:48:22.570749+00:00
-- url     : https://prove2.me/theorems/c99e44da-fc7a-524a-ab3d-f014d750bd49
-- title:
--   P2 M Global Theory BSP Height is Disc Map comp  a85797bcf4cb: P2 M Global Theory BSP Height is Disc Map comp  a85797bcf4cb
-- statement:
--   The P2 M Global Theory BSP Height is Disc Map comp  a85797bcf4cb construction uses the P2 M Global Theory BSP Height is Disc Map comp  a85797bcf4cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscPeriodComparisonRelationMapPrismHom.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscPeriodComparisonRelationMapPrismHom.lean#L13-L17

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBreuilKisinHomUniformizerFrobeniusLeStatement
import Definitions.hex_c8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscPeriodComparisonRelationMapPrismHom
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.Height

theorem P2M_GlobalTheory_BSP_Height_isDiscMap_comp__a85797bcf4cb {l : ℕ} {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']
    {u : A} {u' : A'} {u'' : A''} {ρ ρ' ρ'' : ℝ≥0} {f : A →+* A'} {g : A' →+* A''}
    {F : Disc l u ρ →+* Disc l u' ρ'} {G : Disc l u' ρ' →+* Disc l u'' ρ''}
    (hF : IsDiscMap f F) (hG : IsDiscMap g G) : IsDiscMap (g.comp f) (G.comp F) := by sorry

alias «GlobalTheory».«BSP».«Height».«isDiscMap_comp'» := P2M_GlobalTheory_BSP_Height_isDiscMap_comp__a85797bcf4cb
