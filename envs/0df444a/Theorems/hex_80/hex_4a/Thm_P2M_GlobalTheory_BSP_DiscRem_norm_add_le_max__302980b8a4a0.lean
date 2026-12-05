-- Prove2me | Theorems.hex_80.hex_4a.Thm_P2M_GlobalTheory_BSP_DiscRem_norm_add_le_max__302980b8a4a0
-- name    : P2M_GlobalTheory_BSP_DiscRem_norm_add_le_max__302980b8a4a0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:47.758088+00:00
-- url     : https://prove2.me/theorems/804ac115-20a9-53da-94a4-bd8987a107b7
-- title:
--   P2 M Global Theory BSP Disc Rem norm add le max  302980b8a4a0: P2 M Global Theory BSP Disc Rem norm add le max  302980b8a4a0
-- statement:
--   The P2 M Global Theory BSP Disc Rem norm add le max  302980b8a4a0 construction uses the P2 M Global Theory BSP Disc Rem norm add le max  302980b8a4a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPolyEqZeroOfDiscDvd.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPolyEqZeroOfDiscDvd.lean#L12-L17

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_0b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDiscStatement
import Definitions.hex_54.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPolyEqZeroOfDiscDvd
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscRem

theorem P2M_GlobalTheory_BSP_DiscRem_norm_add_le_max__302980b8a4a0 (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0) (x y : Disc l u ρ) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by sorry

alias «GlobalTheory».«BSP».«DiscRem».«norm_add_le_max'» := P2M_GlobalTheory_BSP_DiscRem_norm_add_le_max__302980b8a4a0
