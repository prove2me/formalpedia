-- Prove2me | Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_card_eq_of_linIndep_spanning_deRham
-- name    : GlobalTheory.T.card_eq_of_linIndep_spanning_deRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:33.116644+00:00
-- url     : https://prove2.me/theorems/9f0bae37-eb3c-5b2d-86c7-aeb1b3892dd6
-- title:
--   T: card eq of lin Indep spanning de Rham
-- statement:
--   The T construction uses the card eq of lin Indep spanning de Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardEqOfLinIndepSpanningDeRhamStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardEqOfLinIndepSpanningDeRhamStatement.lean#L18-L19

import Mathlib
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardEqOfLinIndepSpanningDeRham
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_30.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFacts
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSTmul
import Definitions.hex_99.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtFixing
import Definitions.hex_74.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardEqOfLinIndepSpanningDeRhamStatement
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
open GlobalTheory.HodgeAt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_eq_of_linIndep_spanning_deRham : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (a m : ℕ) (w : Fin m → Fin a → P.R.BdR), (∀ β : Fin m → P.R.BdR, ∑ i, β i • w i = 0 → β = 0) → (∀ j, ∃ u : Fin m → P.R.BdR, ∑ i, u i • w i = Pi.single j 1) → m = a := by sorry
