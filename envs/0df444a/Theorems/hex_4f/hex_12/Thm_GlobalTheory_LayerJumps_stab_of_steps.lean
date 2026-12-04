-- Prove2me | Theorems.hex_4f.hex_12.Thm_GlobalTheory_LayerJumps_stab_of_steps
-- name    : GlobalTheory.LayerJumps.stab_of_steps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:39:20.685182+00:00
-- url     : https://prove2.me/theorems/4f12b920-730a-596c-8344-60918e46875d
-- title:
--   Layer Jumps: stab of steps
-- statement:
--   The Layer Jumps construction uses the stab of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LayerDdRBounds.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LayerDdRBounds.lean#L20-L39

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_f2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LayerDdRBounds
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
open GlobalTheory GlobalTheory.LayerJumps
open Module

theorem GlobalTheory.LayerJumps.stab_of_steps {L M : Type} [Field L] [AddCommGroup M] [Module L M] (F : ℤ → Submodule L M)
    (anti : ∀ a, F (a + 1) ≤ F a) (fin : ∀ a, FiniteDimensional L (F a)) (N : ℕ)
    (h : ∀ a : ℤ, (N : ℤ) < |a| → finrank L (F (a + 1)) = finrank L (F a)) :
    (∀ a ≤ -(N : ℤ), F a = F (-(N : ℤ))) ∧ ∀ b, (N : ℤ) + 1 ≤ b → F b = F ((N : ℤ) + 1) := by sorry
