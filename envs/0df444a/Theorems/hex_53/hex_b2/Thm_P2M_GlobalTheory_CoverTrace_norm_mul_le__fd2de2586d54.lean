-- Prove2me | Theorems.hex_53.hex_b2.Thm_P2M_GlobalTheory_CoverTrace_norm_mul_le__fd2de2586d54
-- name    : P2M_GlobalTheory_CoverTrace_norm_mul_le__fd2de2586d54
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:01.685484+00:00
-- url     : https://prove2.me/theorems/53b2014a-8a6e-53b7-a540-0492b0bed298
-- title:
--   P2 M Global Theory Cover Trace norm mul le  fd2de2586d54: P2 M Global Theory Cover Trace norm mul le  fd2de2586d54
-- statement:
--   The P2 M Global Theory Cover Trace norm mul le  fd2de2586d54 construction uses the P2 M Global Theory Cover Trace norm mul le  fd2de2586d54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L28-L34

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

theorem P2M_GlobalTheory_CoverTrace_norm_mul_le__fd2de2586d54 {ι κ μ : Type} [Fintype κ] {A : Matrix ι κ E} {C : Matrix κ μ E} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ i j, ‖A i j‖ ≤ α) (hC : ∀ i j, ‖C i j‖ ≤ β) (i : ι) (k : μ) :
    ‖(A * C) i k‖ ≤ α * β := by sorry

alias «GlobalTheory».«CoverTrace».«norm_mul_le'» := P2M_GlobalTheory_CoverTrace_norm_mul_le__fd2de2586d54
