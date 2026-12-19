-- Prove2me | Theorems.hex_ba.hex_81.Thm_GlobalTheory_CoefCoord_norm_le_one_of_isIntegral
-- name    : GlobalTheory.CoefCoord.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:07:13.89381+00:00
-- url     : https://prove2.me/theorems/ba81d910-d6ca-56d2-852c-dfd82ab73d5c
-- title:
--   Coef Coord: norm le one of is Integral
-- statement:
--   The Coef Coord construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L12-L18

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Theorems.hex_f1.hex_07.Thm_GlobalTheory_EmbThroughCompletion_norm_le_one_of_isIntegral
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_HeckeVal_norm_le_one_of_isIntegral
import Theorems.hex_d8.hex_13.Thm_GlobalTheory_SplitEmbSep_norm_le_one_of_isIntegral
import Theorems.hex_89.hex_1d.Thm_PI_ProdFormulaE_TrIntP_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.CoefCoord
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CoefCoord.norm_le_one_of_isIntegral (x : PadicAlgCl l) (h : IsIntegral ℤ_[l] x) : ‖x‖ ≤ 1 := by sorry
