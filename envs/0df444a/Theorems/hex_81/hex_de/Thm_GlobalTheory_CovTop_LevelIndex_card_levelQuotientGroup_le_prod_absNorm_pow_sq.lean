-- Prove2me | Theorems.hex_81.hex_de.Thm_GlobalTheory_CovTop_LevelIndex_card_levelQuotientGroup_le_prod_absNorm_pow_sq
-- name    : GlobalTheory.CovTop.LevelIndex.card_levelQuotientGroup_le_prod_absNorm_pow_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:20:36.421037+00:00
-- url     : https://prove2.me/theorems/81de9d3b-665c-5b99-a30c-2ed660614ba6
-- title:
--   Level Index: card level Quotient Group le prod abs Norm pow sq
-- statement:
--   The Level Index construction uses the card level Quotient Group le prod abs Norm pow sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIndexBoundOfPublished.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIndexBoundOfPublished.lean#L31-L35

import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_04.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndexBoundOfPublished
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.LevelIndex
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CovTop.LevelIndex.card_levelQuotientGroup_le_prod_absNorm_pow_sq (Pg : Finset (Pl E)) (r : ℕ) :
    Nat.card (G0 Pg r) ≤ (∏ PP ∈ Pg, Ideal.absNorm PP.asIdeal) ^ (r ^ 2) := by sorry
