-- Prove2me | Theorems.hex_7f.hex_ac.Thm_GlobalTheory_Mean4_eventually_dominant_shift
-- name    : GlobalTheory.Mean4.eventually_dominant_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:30.354558+00:00
-- url     : https://prove2.me/theorems/7fac7c6b-61e5-517e-a341-00539c682bd9
-- title:
--   Mean4: eventually dominant shift
-- statement:
--   The Mean4 construction uses the eventually dominant shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZero.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZero.lean#L21-L32

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_49.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.eventually_dominant_shift {D : D7} {Y : ShimX D.what₂.Tau} (A : SlopeTestRemainingChoices Y) (u : Wt Y) (hu : RegDom u) :
    ∀ᶠ s : ℝ in 𝓝 0, Dominant Y (A.sh u s) := by sorry
