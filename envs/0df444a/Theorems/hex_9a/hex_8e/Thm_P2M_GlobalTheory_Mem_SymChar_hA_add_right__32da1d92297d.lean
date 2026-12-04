-- Prove2me | Theorems.hex_9a.hex_8e.Thm_P2M_GlobalTheory_Mem_SymChar_hA_add_right__32da1d92297d
-- name    : P2M_GlobalTheory_Mem_SymChar_hA_add_right__32da1d92297d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:55:31.14835+00:00
-- url     : https://prove2.me/theorems/9a8e81dc-6d83-541f-823d-ebf9debb0be3
-- title:
--   P2 M Global Theory Mem Sym Char h A add right  32da1d92297d: P2 M Global Theory Mem Sym Char h A add right  32da1d92297d
-- statement:
--   The P2 M Global Theory Mem Sym Char h A add right  32da1d92297d construction uses the P2 M Global Theory Mem Sym Char h A add right  32da1d92297d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L53-L55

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

theorem P2M_GlobalTheory_Mem_SymChar_hA_add_right__32da1d92297d (X : HidaSetting D) (x y z : VA X.B.I) :
    hA X.B.I x (y + z) = hA X.B.I x y + hA X.B.I x z := by sorry

alias «GlobalTheory».«Mem».«SymChar».«hA_add_right'» := P2M_GlobalTheory_Mem_SymChar_hA_add_right__32da1d92297d
