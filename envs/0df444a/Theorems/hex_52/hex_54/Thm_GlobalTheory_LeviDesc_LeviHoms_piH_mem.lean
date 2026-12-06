-- Prove2me | Theorems.hex_52.hex_54.Thm_GlobalTheory_LeviDesc_LeviHoms_piH_mem
-- name    : GlobalTheory.LeviDesc.LeviHoms.piH_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:16.371952+00:00
-- url     : https://prove2.me/theorems/5254e23b-1771-5f26-a5bc-cf3ffbbc9658
-- title:
--   Levi Homs: pi H mem
-- statement:
--   The Levi Homs construction uses the pi H mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicLeviProjectionUnipotent.lean#L198-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicLeviProjectionUnipotent.lean#L198-L208

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAverageUnipotentLocallyConstantCompactSuppor
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_26.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotent
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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

theorem GlobalTheory.LeviDesc.LeviHoms.piH_mem (k : parP a n w) (hk : k ∈ (GlobalTheory.LFun.KGL w n).subgroupOf (parP a n w)) :
    piH h w k ∈ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b) := by sorry
