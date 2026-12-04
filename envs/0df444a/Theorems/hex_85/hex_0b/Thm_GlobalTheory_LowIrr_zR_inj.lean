-- Prove2me | Theorems.hex_85.hex_0b.Thm_GlobalTheory_LowIrr_zR_inj
-- name    : GlobalTheory.LowIrr.zR_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:43.857126+00:00
-- url     : https://prove2.me/theorems/850b10e7-7d95-50b4-8bf7-84e0a499b642
-- title:
--   Low Irr: z R inj
-- statement:
--   The Low Irr construction uses the z R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EabIsKCInr.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EabIsKCInr.lean#L18-L21

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.zR_inj (P Q R S : ℕ) : Function.Injective (zR P Q R S) := by sorry
