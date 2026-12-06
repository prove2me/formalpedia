-- Prove2me | Theorems.hex_79.hex_8c.Thm_GlobalTheory_BCT_TrKer_phiFun_apply
-- name    : GlobalTheory.BCT.TrKer.phiFun_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:25.901242+00:00
-- url     : https://prove2.me/theorems/798c25e5-3859-5956-ada5-8b15e2062d58
-- title:
--   Tr Ker: phi Fun apply
-- statement:
--   The Tr Ker construction uses the phi Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSplitFinMulSplitInf.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSplitFinMulSplitInf.lean#L62-L63

import Mathlib
import Definitions.hex_c6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWsp
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.TrKer.phiFun_apply (lam : InfinitePlace E → DomWeight n) (F : finU E n → Module.Dual ℂ (Wsp lam))
    (w : Wsp lam) (g : UA E n) : phiFun lam F w g = F (splitFin E n g) (wInf lam g w) := by sorry

attribute [defeq] GlobalTheory.BCT.TrKer.phiFun_apply
