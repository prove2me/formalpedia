-- Prove2me | Theorems.hex_64.hex_27.Thm_GlobalTheory_BSP_WDelta_deltaS_C_teich
-- name    : GlobalTheory.BSP.WDelta.deltaS_C_teich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:22.178081+00:00
-- url     : https://prove2.me/theorems/6427fecc-a9b3-577b-aef9-bdfacfeb59ea
-- title:
--   WDelta: delta S C teich
-- statement:
--   The WDelta construction uses the delta S C teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L57-L67

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDelta
variable {l : ℕ} {A : Type} [CommRing A]
variable (l) (a : ℕ) [hl : Fact l.Prime] [NeZero a]

theorem GlobalTheory.BSP.WDelta.deltaS_C_teich (x : Fq l a) :
    (deltaS l a).δ (PowerSeries.C (WittVector.teichmuller l x)) = 0 := by sorry
