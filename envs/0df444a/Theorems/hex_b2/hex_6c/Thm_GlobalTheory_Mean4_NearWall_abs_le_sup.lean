-- Prove2me | Theorems.hex_b2.hex_6c.Thm_GlobalTheory_Mean4_NearWall_abs_le_sup
-- name    : GlobalTheory.Mean4.NearWall.abs_le_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:27.199067+00:00
-- url     : https://prove2.me/theorems/b26cd48a-6beb-50f7-85df-28c37cd8df62
-- title:
--   Near Wall: abs le sup
-- statement:
--   The Near Wall construction uses the abs le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L54-L55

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

theorem GlobalTheory.Mean4.NearWall.abs_le_sup (u : Wt Y) (τ : D.what₂.Tau) (i : Fin Y.N) : |u τ i| ≤ supAbs Y u := by sorry
