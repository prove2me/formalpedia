-- Prove2me | Theorems.hex_8a.hex_fc.Thm_GlobalTheory_GoodCharsCompare_ConclRange_mono
-- name    : GlobalTheory.GoodCharsCompare.ConclRange.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:26.57006+00:00
-- url     : https://prove2.me/theorems/8afc9af2-eb7d-5871-9f48-838e8b46be37
-- title:
--   Concl Range: mono
-- statement:
--   The Concl Range construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L22-L35

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
variable {K G : Type} [Field K] [Group G]

theorem GlobalTheory.GoodCharsCompare.ConclRange.mono {σ : K →+* ℂ} {Y Y' : Set (G → ℂ)} (h : ConclRange σ Y) (hY : Y' ⊆ Y) : ConclRange σ Y' := by sorry
