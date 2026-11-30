-- Prove2me | Theorems.hex_92.hex_65.Thm_GlobalTheory_Mean4_exists_exactAt
-- name    : GlobalTheory.Mean4.exists_exactAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:34.406712+00:00
-- url     : https://prove2.me/theorems/926599d5-2f70-5420-82b5-54822421dbf6
-- title:
--   Mean4: exists exact At
-- statement:
--   The Mean4 construction uses the exists exact At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactAsymptoticExists.lean#L36-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactAsymptoticExists.lean#L36-L90

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionalsStatement
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbeddingStatement
import Definitions.hex_1e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConvergesStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAsymptoticExists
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

theorem GlobalTheory.Mean4.exists_exactAt : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), 0 < Y.vol → ShapeF Φ hh → Change Φ → ∀ B₀ : ℝ, 2 ≤ B₀ → ∃ a b : ℝ, ExactAt Φ hh B₀ a b := by sorry
