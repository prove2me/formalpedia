-- Prove2me | Theorems.hex_64.hex_99.Thm_GlobalTheory_TypeSize_typePrime_sizes_le_budget_single
-- name    : GlobalTheory.TypeSize.typePrime_sizes_le_budget_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:57.527245+00:00
-- url     : https://prove2.me/theorems/64998f90-9423-59bd-89bf-8a91ff0752f8
-- title:
--   Type Size: type Prime sizes le budget single
-- statement:
--   The Type Size construction uses the type Prime sizes le budget single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeSizesLeBudgetFamily.lean#L80-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePrimeSizesLeBudgetFamily.lean#L80-L134

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_09.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeSize
variable {D : D7}

theorem GlobalTheory.TypeSize.typePrime_sizes_le_budget_single {L : SizeData₂ D} (h : SizesAt L) (P : ParameterChoice' D L) (hx : 2 ≤ L.sc.x) (c : ErrC) (Cd C₂ : ℝ)
    (h2 : FactDGam D C₂) :
    WeightDegreeSizes.TypePrimeSizeBound D L c Cd (|(6 + 4 * |Cd|)| * (P.CYL + 1) + 2 * |C₂| + 4 * |c.g| * (P.CYL + 1)) := by sorry
