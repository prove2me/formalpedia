-- Prove2me | Theorems.hex_aa.hex_ad.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_ad_letter
-- name    : GlobalTheory.CompanionTheory.RealMult.Lift.ad_letter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:54.596125+00:00
-- url     : https://prove2.me/theorems/aaad8490-8b65-5b12-a0ca-271e62ff24f2
-- title:
--   Lift: ad letter
-- statement:
--   The Lift construction uses the ad letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L68-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L68-L85

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_17.hex_28.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_RhoSurj
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Lift
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.LK (ev allT)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.RealMult.Lift.ad_letter (h : Pair2 E1 E2) (c d : Fin n) (s : Bool) (a b : Fin n) :
    (E1 c d + E2 c d) * (if s then E1 a b else E2 a b) - (if s then E1 a b else E2 a b) * (E1 c d + E2 c d) =
      (if d = a then (if s then E1 c b else E2 c b) else 0) - (if b = c then (if s then E1 a d else E2 a d) else 0) := by sorry
