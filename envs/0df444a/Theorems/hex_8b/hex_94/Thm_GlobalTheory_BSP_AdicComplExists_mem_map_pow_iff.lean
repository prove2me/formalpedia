-- Prove2me | Theorems.hex_8b.hex_94.Thm_GlobalTheory_BSP_AdicComplExists_mem_map_pow_iff
-- name    : GlobalTheory.BSP.AdicComplExists.mem_map_pow_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:27:25.803385+00:00
-- url     : https://prove2.me/theorems/8b944be7-d000-58fb-9251-64284160ae60
-- title:
--   Adic Compl Exists: mem map pow iff
-- statement:
--   The Adic Compl Exists construction uses the mem map pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsAdicCompletionMapOfFg.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsAdicCompletionMapOfFg.lean#L15-L20

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_6e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsAdicCompletionMapOfFg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.AdicComplExists
variable {L : Type} [CommRing L] {J : Ideal L}

theorem GlobalTheory.BSP.AdicComplExists.mem_map_pow_iff (hfg : J.FG) (n : ℕ) (y : AdicCompletion J L) :
    y ∈ (J ^ n).map (algebraMap L (AdicCompletion J L)) ↔ AdicCompletion.evalₐ J n y = 0 := by sorry
