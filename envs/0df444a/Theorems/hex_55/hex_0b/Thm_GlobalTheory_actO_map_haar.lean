-- Prove2me | Theorems.hex_55.hex_0b.Thm_GlobalTheory_actO_map_haar
-- name    : GlobalTheory.actO_map_haar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:28.206214+00:00
-- url     : https://prove2.me/theorems/550b936a-098e-5dae-84e7-2eb83a13b11c
-- title:
--   Global Theory: act O map haar
-- statement:
--   The Global Theory construction uses the act O map haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActOMapHaar.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActOMapHaar.lean#L11-L28

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEqStatement
import Definitions.hex_ad.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryAdelicMatrixAddHaarStatement
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOMapHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.actO_map_haar : ∀ (D : D7) (S T : HSp D) (g : GA D S) (h : GA D T) (μ : Measure (WO S T)),
    μ.IsAddHaarMeasure → μ.map (actO S T g h) = μ := by sorry
