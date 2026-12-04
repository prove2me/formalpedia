-- Prove2me | Theorems.hex_4e.hex_d6.Thm_GlobalTheory_CapelliRoots_two_roots
-- name    : GlobalTheory.CapelliRoots.two_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:10.972704+00:00
-- url     : https://prove2.me/theorems/4ed675f5-f2fd-5198-8fc8-0c9024ae5c8e
-- title:
--   Capelli Roots: two roots
-- statement:
--   The Capelli Roots construction uses the two roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L67-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L67-L98

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CapelliRoots

theorem GlobalTheory.CapelliRoots.two_roots {n : ℕ} (f : Fin n → ℂ) (r1 r2 : ℂ) (G : Polynomial ℂ) (k : ℂ) (hk : k ≠ 0)
    (h : ∀ u, (∏ s, (u - f s)) * k = (u - r1) * (u - r2) * G.eval u) :
    ∃ i j, i ≠ j ∧ f i = r2 ∧ f j = r1 := by sorry
