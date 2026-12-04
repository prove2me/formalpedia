-- Prove2me | Theorems.hex_90.hex_26.Thm_GlobalTheory_CoverTrace_core
-- name    : GlobalTheory.CoverTrace.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:16:12.699759+00:00
-- url     : https://prove2.me/theorems/902690c4-5b6e-5336-97eb-60b2052b2782
-- title:
--   Cover Trace: core
-- statement:
--   The Cover Trace construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePowEqAlongLatticeTowerCover.lean#L69-L92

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

theorem GlobalTheory.CoverTrace.core {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι ι E) (U' : Matrix κ κ E) (P : Matrix ι κ E) (t v : ι → E) (v' T' : κ → E)
    (B τ ε δ : ℝ) (hB : 1 ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hU : ∀ i j, ‖U i j‖ ≤ B) (hU' : ∀ i j, ‖U' i j‖ ≤ B) (ht : ∀ i, ‖t i‖ ≤ τ) (hv' : ∀ s, ‖v' s‖ ≤ 1)
    (hv : ∀ i, ‖(v - P *ᵥ v') i‖ ≤ ε) (hc : ∀ i j, ‖(U * P - P * U') i j‖ ≤ δ)
    (hT : ∀ s, ‖(t ᵥ* P - T') s‖ ≤ ε) (n : ℕ) :
    ‖(U ^ n *ᵥ v) ⬝ᵥ t - (U' ^ n *ᵥ v') ⬝ᵥ T'‖ ≤ B ^ n * ε * τ + B ^ n * δ * τ + B ^ n * ε := by sorry
