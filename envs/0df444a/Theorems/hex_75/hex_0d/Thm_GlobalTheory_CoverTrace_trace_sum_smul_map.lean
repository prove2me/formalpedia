-- Prove2me | Theorems.hex_75.hex_0d.Thm_GlobalTheory_CoverTrace_trace_sum_smul_map
-- name    : GlobalTheory.CoverTrace.trace_sum_smul_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:16:38.276634+00:00
-- url     : https://prove2.me/theorems/750d27f9-07dc-5a84-bc85-fdf7ed4dc0ba
-- title:
--   Cover Trace: trace sum smul map
-- statement:
--   The Cover Trace construction uses the trace sum smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L133-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L133-L141

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePowEqAlongLatticeTowerCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CoverTrace
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CoverTrace.trace_sum_smul_map {a : ℕ} {ι : Type} [Fintype ι] (w : ι → ℂ_[l])
    (M : ι → Matrix (Fin a) (Fin a) (Om l)) (f : Om l →+* ℂ_[l]) :
    (∑ i, w i • (M i).map f).trace = w ⬝ᵥ fun i => f (M i).trace := by sorry
