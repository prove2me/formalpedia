-- Prove2me | Theorems.hex_98.hex_e4.Thm_GlobalTheory_Mean4O_norm_le_of_supAbs_le
-- name    : GlobalTheory.Mean4O.norm_le_of_supAbs_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:38:30.004302+00:00
-- url     : https://prove2.me/theorems/98e44879-8545-561c-9366-9e5538e39fb8
-- title:
--   Mean4 O: norm le of sup Abs le
-- statement:
--   The Mean4 O construction uses the norm le of sup Abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizePositiveHeightsOfTie.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizePositiveHeightsOfTie.lean#L12-L17

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.norm_le_of_supAbs_le {D : D7} (Y : ShimX D.what₂.Tau) (u : Wt Y) (L : ℝ) (h : supAbs Y u ≤ L) : ‖u‖ ≤ L := by sorry
