-- Prove2me | Theorems.hex_7f.hex_fd.Thm_GlobalTheory_LeviDesc_LeviHoms_uH_mem_iff
-- name    : GlobalTheory.LeviDesc.LeviHoms.uH_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:19:17.157872+00:00
-- url     : https://prove2.me/theorems/7ffd4ee5-9d58-5bab-94eb-0e3269ed8554
-- title:
--   Levi Homs: u H mem iff
-- statement:
--   The Levi Homs construction uses the u H mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicLeviProjectionUnipotent.lean#L210-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicLeviProjectionUnipotent.lean#L210-L222

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAverageUnipotentLocallyConstantCompactSuppor
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_26.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotent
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
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.LeviHoms
variable {E : Type} [Field E] [NumberField E] {n a b : ℕ} (h : a + b = n) (w : Pl E)

theorem GlobalTheory.LeviDesc.LeviHoms.uH_mem_iff (X : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E))) :
    uH h w X ∈ (GlobalTheory.LFun.KGL w n).subgroupOf (parP a n w) ↔ X ∈ intMat a b w := by sorry
