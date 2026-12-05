-- Prove2me | Theorems.hex_74.hex_cf.Thm_GlobalTheory_admissible_eventually_iff_mem_cls
-- name    : GlobalTheory.admissible_eventually_iff_mem_cls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:37.345826+00:00
-- url     : https://prove2.me/theorems/74cfe243-bc04-5d19-b972-6a34ee654cdc
-- title:
--   Global Theory: admissible eventually iff mem cls
-- statement:
--   The Global Theory construction uses the admissible eventually iff mem cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleClassAdmissible.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleClassAdmissible.lean#L18-L41

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientKerIffFullLattices
import Definitions.hex_0d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopDataOfSlotHyps
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_a6.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleClassAdmissible
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option synthInstance.maxHeartbeats 400000
open ReciprocityTheory.Def (Z1 B1 H1)
open TensorProduct

theorem GlobalTheory.admissible_eventually_iff_mem_cls : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P) {M : Type} [AddCommGroup M]
    [Module S.O M] (W : Representation S.O S.G M) (X : Type) [AddCommGroup X] [Module S.O X] [Finite X],
    (∃ a : ℕ, ∀ x : X, S.Γ.lam ^ a • x = 0) →
    (∀ (a : ℕ) (ha : ∀ x : X, S.Γ.lam ^ a • x = 0), 1 ≤ a →
      S.cls W X = admAt (P.PD S.K) S.emb S.Γ S.D.t S.D.Ut W X a ha) →
    ∀ z : ↥(Z1 (twCoef W S.Γ.χ₁ X) ⊤),
      ((∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ ha : (∀ x : X, S.Γ.lam ^ a • x = 0), S.admitted (Ea W S.Γ.χ₁ ha z)) ↔
        Submodule.Quotient.mk z ∈ S.cls W X) := by sorry
