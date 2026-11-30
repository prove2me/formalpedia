-- Prove2me | Theorems.hex_b4.hex_aa.Thm_GlobalTheory_Mean4_continuous_evS
-- name    : GlobalTheory.Mean4.continuous_evS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:45:02.65475+00:00
-- url     : https://prove2.me/theorems/b4aa0ae9-711c-53ed-ab15-b773f38093f9
-- title:
--   Mean4: continuous ev S
-- statement:
--   The Mean4 construction uses the continuous ev S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L41-L47

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySize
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
open GlobalTheory GlobalTheory.Mean4
variable {D : D7} {Y : ShimX D.what₂.Tau}

theorem GlobalTheory.Mean4.continuous_evS (P : MvPolynomial (Option (D.what₂.Tau × Fin Y.N)) ℝ) :
    Continuous fun u : Wt Y => evS Y P u 0 := by sorry
