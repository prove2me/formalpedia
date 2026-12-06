-- Prove2me | Theorems.hex_88.hex_a0.Thm_GlobalTheory_LeviDesc_twCent_blk_le_parP
-- name    : GlobalTheory.LeviDesc.twCent_blk_le_parP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:46:49.969037+00:00
-- url     : https://prove2.me/theorems/88a02563-6ecb-545d-90fb-a3563d5c0335
-- title:
--   Levi Desc: tw Cent blk le par P
-- statement:
--   The Levi Desc construction uses the tw Cent blk le par P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerBlockLeParabolic.lean#L25-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerBlockLeParabolic.lean#L25-L77

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_76.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerBis
import Definitions.hex_0e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolic
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc

theorem GlobalTheory.LeviDesc.twCent_blk_le_parP : ∀ (E : Type) [Field E] [NumberField E] (n a b : ℕ) (h : a + b = n) (w : Pl E)
    (m : GLw a w × GLw b w), (m.1.val.charpoly * m.2.val.charpoly).Separable →
    twCent (MonoidHom.id (GLw n w)) (blk h w m 0) ≤ GlobalTheory.LeviDesc.parP a n w := by sorry
