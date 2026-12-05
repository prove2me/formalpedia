-- Prove2me | Theorems.hex_67.hex_cd.Thm_P2M_GlobalTheory_Mem_SymChar_hA_sub_right__67ce10f37403
-- name    : P2M_GlobalTheory_Mem_SymChar_hA_sub_right__67ce10f37403
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:16.659171+00:00
-- url     : https://prove2.me/theorems/67cd352f-e7c6-57dc-969d-7a7adaf26b47
-- title:
--   P2 M Global Theory Mem Sym Char h A sub right  67ce10f37403: P2 M Global Theory Mem Sym Char h A sub right  67ce10f37403
-- statement:
--   The P2 M Global Theory Mem Sym Char h A sub right  67ce10f37403 construction uses the P2 M Global Theory Mem Sym Char h A sub right  67ce10f37403 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L109-L111

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar
variable {D : D7}

theorem P2M_GlobalTheory_Mem_SymChar_hA_sub_right__67ce10f37403 (X : HidaSetting D) (x y z : VA X.B.I) :
    hA X.B.I x (y - z) = hA X.B.I x y - hA X.B.I x z := by sorry

alias «GlobalTheory».«Mem».«SymChar».«hA_sub_right'» := P2M_GlobalTheory_Mem_SymChar_hA_sub_right__67ce10f37403
