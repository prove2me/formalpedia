-- Prove2me | Theorems.hex_4d.hex_64.Thm_GlobalTheory_HWL_isExp_iff_ev
-- name    : GlobalTheory.HWL.isExp_iff_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:37.411891+00:00
-- url     : https://prove2.me/theorems/4d64dd93-2ec7-506e-afc4-dab296d08795
-- title:
--   HWL: is Exp iff ev
-- statement:
--   The HWL construction uses the is Exp iff ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L307-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L307-L316

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}

theorem GlobalTheory.HWL.isExp_iff_ev {ζ : ↥LL.1} (hζ : ‖(ζ : Om l) - 1‖ < 1) {a : PowerSeries ↥LL.1} (ha : Conv a)
    (e : PowerSeries ↥LL.1) : IsExp ζ a e ↔ Ev (C ζ * exp ↥LL.1 - 1) a e := by sorry
