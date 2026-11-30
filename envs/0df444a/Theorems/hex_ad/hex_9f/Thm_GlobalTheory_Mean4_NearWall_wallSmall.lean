-- Prove2me | Theorems.hex_ad.hex_9f.Thm_GlobalTheory_Mean4_NearWall_wallSmall
-- name    : GlobalTheory.Mean4.NearWall.wallSmall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:23.461339+00:00
-- url     : https://prove2.me/theorems/ad9f7293-3666-5678-904a-dcc70bc49caa
-- title:
--   Near Wall: wall Small
-- statement:
--   The Near Wall construction uses the wall Small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L119-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L119-L256

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mean4.NearWall.wallSmall : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), 2 < D.R.f * (Y.N - 1) → Positive A → Squeeze A →
    Heights A → Degrees A → WallSmall A := by sorry
