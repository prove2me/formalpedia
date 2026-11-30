-- Prove2me | Theorems.hex_50.hex_33.Thm_GlobalTheory_Mean4_wallPt_sub_norm_le
-- name    : GlobalTheory.Mean4.wallPt_sub_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:45:02.065325+00:00
-- url     : https://prove2.me/theorems/50339df6-6bd1-5aec-9e53-7ca3d63dfd72
-- title:
--   Mean4: wall Pt sub norm le
-- statement:
--   The Mean4 construction uses the wall Pt sub norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallBoundOfPolySize.lean#L24-L39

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

theorem GlobalTheory.Mean4.wallPt_sub_norm_le (A : SlopeTestRemainingChoices Y) (τ₀ : D.what₂.Tau) (u : Wt Y) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖wallPt (A.sh (offWall Y τ₀ t u) (t ^ 2)) (t ^ 2) - wallPt u 0‖ ≤ (3 + ‖A.dir‖) * t := by sorry
