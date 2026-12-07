-- Prove2me | Theorems.hex_55.hex_c3.Thm_P2M_GlobalTheory_T_isDR_of_links__4419861c008e
-- name    : P2M_GlobalTheory_T_isDR_of_links__4419861c008e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:14:33.061481+00:00
-- url     : https://prove2.me/theorems/55c330cb-7987-5e22-94b6-aa812ffa3c8e
-- title:
--   P2 M Global Theory T is DR of links  4419861c008e: P2 M Global Theory T is DR of links  4419861c008e
-- statement:
--   The P2 M Global Theory T is DR of links  4419861c008e construction uses the P2 M Global Theory T is DR of links  4419861c008e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinksStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinksStatement.lean#L11-L12

import Mathlib
import Definitions.hex_d0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinks
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinksStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isDR_of_links__4419861c008e : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d N : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (tw : Tower ρ) (F : ∀ n, Frame bk N (tw.d' n) fun g => (tw.ρ' n g).val) (F₀ : Frame bk N d fun g => (ρ g).val) (r : ℕ), (∀ n, ∃ m, n ≤ m ∧ Link bk F₀.T (F m).T (tw.Pi m) n r) → (∀ n, (F n).IsDR) → F₀.IsDR := by sorry

alias «GlobalTheory».«T».«isDR_of_links'» := P2M_GlobalTheory_T_isDR_of_links__4419861c008e
