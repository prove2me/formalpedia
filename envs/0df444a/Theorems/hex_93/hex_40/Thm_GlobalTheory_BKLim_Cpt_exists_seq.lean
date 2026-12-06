-- Prove2me | Theorems.hex_93.hex_40.Thm_GlobalTheory_BKLim_Cpt_exists_seq
-- name    : GlobalTheory.BKLim.Cpt.exists_seq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:15:24.851758+00:00
-- url     : https://prove2.me/theorems/9340d598-5369-51df-8a77-a9e12a1d714d
-- title:
--   Cpt: exists seq
-- statement:
--   The Cpt construction uses the exists seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinQuotientEisensteinCompactness.lean#L27-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinQuotientEisensteinCompactness.lean#L27-L77

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratPeriodMatrixExistsFixedFrobeniusSolution
import Definitions.hex_a3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteBreuilKisinQuotientPrimePowXPowStatement
import Definitions.hex_ce.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinCompactness
import Theorems.hex_a1.hex_6d.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_exists_seq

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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.Cpt

theorem GlobalTheory.BKLim.Cpt.exists_seq {R : Type} [CommRing R] (I : ℕ → Ideal R) (hI : ∀ n, I (n + 1) ≤ I n) (hI0 : I 0 = ⊤)
    (hfin : ∀ n, Finite (R ⧸ I n)) (ι : Type) [Finite ι] (Q : ℕ → (ι → R) → Prop)
    (hmono : ∀ n x, Q (n + 1) x → Q n x) (hcong : ∀ n x y, Q n x → (∀ i, x i - y i ∈ I n) → Q n y)
    (hex : ∀ n, ∃ x, Q n x) :
    ∃ y : ℕ → ι → R, (∀ n, Q n (y n)) ∧ ∀ n i, y (n + 1) i - y n i ∈ I n := by sorry
