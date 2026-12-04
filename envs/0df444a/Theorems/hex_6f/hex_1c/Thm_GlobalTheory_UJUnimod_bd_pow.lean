-- Prove2me | Theorems.hex_6f.hex_1c.Thm_GlobalTheory_UJUnimod_bd_pow
-- name    : GlobalTheory.UJUnimod.bd_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:52:40.03812+00:00
-- url     : https://prove2.me/theorems/6f1cd130-ff94-56c9-97bc-ed9985254727
-- title:
--   UJUnimod: bd pow
-- statement:
--   The UJUnimod construction uses the bd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariant.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariant.lean#L28-L60

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowthStatement
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariant
import Theorems.hex_91.hex_cd.Thm_GlobalTheory_UnipUnimod_bd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.UJUnimod
variable {n : ℕ}

theorem GlobalTheory.UJUnimod.bd_pow {g : Matrix (Fin n) (Fin n) ℂ} {m : ℕ} (hg : (g - 1) ^ m = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, Bd (g ^ j) (B * ((j : ℝ) + 1) ^ (m + 1)) := by sorry
