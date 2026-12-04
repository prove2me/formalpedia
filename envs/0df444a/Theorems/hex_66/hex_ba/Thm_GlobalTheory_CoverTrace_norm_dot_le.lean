-- Prove2me | Theorems.hex_66.hex_ba.Thm_GlobalTheory_CoverTrace_norm_dot_le
-- name    : GlobalTheory.CoverTrace.norm_dot_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:16:49.768654+00:00
-- url     : https://prove2.me/theorems/66baaa94-0171-523d-8f5d-361bdfe0cefb
-- title:
--   Cover Trace: norm dot le
-- statement:
--   The Cover Trace construction uses the norm dot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L16-L21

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
variable {E : Type} [NormedField E] [IsUltrametricDist E]

theorem GlobalTheory.CoverTrace.norm_dot_le {ι : Type} [Fintype ι] {x y : ι → E} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : ∀ i, ‖x i‖ ≤ α) (hy : ∀ i, ‖y i‖ ≤ β) : ‖x ⬝ᵥ y‖ ≤ α * β := by sorry
