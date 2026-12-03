-- Prove2me | Theorems.hex_73.hex_c1.Thm_Formalism_MainNotions_N_KLift_fin_sel
-- name    : Formalism.MainNotions.N.KLift.fin_sel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:45:18.952088+00:00
-- url     : https://prove2.me/theorems/73c1a0da-bc5d-59dd-af3d-5cdb6636b2de
-- title:
--   KLift: fin sel
-- statement:
--   The KLift construction uses the fin sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L593-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L593-L619

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module

theorem Formalism.MainNotions.N.KLift.fin_sel {LL V : Type} [Field LL] [AddCommGroup V] [Module LL V] [FiniteDimensional LL V] {I : Type} {k : ℕ}
    (Ψ : I → V →ₗ[LL] (Fin k → LL)) (h : ∀ v, (∀ i, Ψ i v = 0) → v = 0) :
    ∃ (m : ℕ) (xs : Fin m → I), ∀ v, (∀ a, Ψ (xs a) v = 0) → v = 0 := by sorry
