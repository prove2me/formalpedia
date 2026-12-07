-- Prove2me | Theorems.hex_a2.hex_b9.Thm_GlobalTheory_BKLim_limit_frame_exists
-- name    : GlobalTheory.BKLim.limit_frame_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:07.545363+00:00
-- url     : https://prove2.me/theorems/a2b919c4-056b-524f-ac10-ebf4d8afb533
-- title:
--   BKLim: limit frame exists
-- statement:
--   The BKLim construction uses the limit frame exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamFrameLimitLatticeBreuilKisinTower.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeRhamFrameLimitLatticeBreuilKisinTower.lean#L16-L24

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFrameIsCrOfLinkedTowerStatement
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinksStatement
import Definitions.hex_7a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinLatticeFrameOfLinkedPreframeStatement
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinBasisLimitLatticeStatement
import Definitions.hex_94.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFrameLimitLatticeBreuilKisinTower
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
open GlobalTheory GlobalTheory.BKLim

theorem GlobalTheory.BKLim.limit_frame_exists : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d N : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (tw : Tower ρ) (F : ∀ n, Frame bk N (tw.d' n) fun g => (tw.ρ' n g).val), (∀ n, (F n).IsDR) → ∃ F₀ : Frame bk N d (fun g => (ρ g).val), F₀.IsDR ∧ ((∀ n, (F n).IsCr) → F₀.IsCr) ∧ ∃ r, ∀ n, ∃ m, n ≤ m ∧ Link bk F₀.T (F m).T (tw.Pi m) n r := by sorry
