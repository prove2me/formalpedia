-- Prove2me | Theorems.hex_9c.hex_f6.Thm_GlobalTheory_MomentParseval_inv_mem
-- name    : GlobalTheory.MomentParseval.inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:55:25.59959+00:00
-- url     : https://prove2.me/theorems/9cf6e953-da39-5244-8cca-140f2cd64020
-- title:
--   Moment Parseval: inv mem
-- statement:
--   The Moment Parseval construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNormSqHermTranslatesOrthonormal.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNormSqHermTranslatesOrthonormal.lean#L23-L30

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MulVecBvecApply
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqHermTranslatesOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.MomentParseval

theorem GlobalTheory.MomentParseval.inv_mem {k r : ℕ} {g : Mx k r} (hg : g ∈ GG k r) : g⁻¹ ∈ GG k r := by sorry
