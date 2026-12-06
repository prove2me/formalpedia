-- Prove2me | Theorems.hex_d1.hex_96.Thm_GlobalTheory_AdjugateAppendColumn_adj_mul
-- name    : GlobalTheory.AdjugateAppendColumn.adj_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:53.845488+00:00
-- url     : https://prove2.me/theorems/d19657de-82f4-5fdc-ac5d-ea5ff828adf3
-- title:
--   Adjugate Append Column: adj mul
-- statement:
--   The Adjugate Append Column construction uses the adj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameInitCols.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameInitCols.lean#L22-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_97.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameInitCols
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_69.hex_97.Thm_GlobalTheory_RatEqui_adj_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul


set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdjugateAppendColumn
open Matrix
variable {E : Type} [Field E] (s : E →+* E)

theorem GlobalTheory.AdjugateAppendColumn.adj_mul {a b c : Type} [Fintype b] (A : Matrix a b E) (B : Matrix b c E) :
    adj s (A * B) = adj s B * adj s A := by sorry
