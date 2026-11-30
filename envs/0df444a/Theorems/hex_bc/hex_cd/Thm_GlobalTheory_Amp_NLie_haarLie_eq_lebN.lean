-- Prove2me | Theorems.hex_bc.hex_cd.Thm_GlobalTheory_Amp_NLie_haarLie_eq_lebN
-- name    : GlobalTheory.Amp.NLie.haarLie_eq_lebN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:05.59214+00:00
-- url     : https://prove2.me/theorems/bccd3d75-8305-5b98-b926-f01ee4d65f76
-- title:
--   NLie: haar Lie eq leb N
-- statement:
--   The NLie construction uses the haar Lie eq leb N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentEqLebesgue.lean#L549-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentEqLebesgue.lean#L549-L578

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_9d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowApplyEqZeroOfStrictUpper
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.NCoord
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NLie
variable {k r : ℕ}

theorem GlobalTheory.Amp.NLie.haarLie_eq_lebN : ∀ k r : ℕ,
    haarLie (Nset k r) 1 = (2 ^ (r * (k + 1) + r * (r - 1)) : ℝ≥0∞) • lebN k r := by sorry
