-- Prove2me | Theorems.hex_c3.hex_64.Thm_P2M_GlobalTheory_Mem_SymChar_hA_smul_right__7e77fe7a9f10
-- name    : P2M_GlobalTheory_Mem_SymChar_hA_smul_right__7e77fe7a9f10
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:15:57.434482+00:00
-- url     : https://prove2.me/theorems/c3647b4d-5b3d-5fe4-b33b-634a7d907a55
-- title:
--   P2 M Global Theory Mem Sym Char h A smul right  7e77fe7a9f10: P2 M Global Theory Mem Sym Char h A smul right  7e77fe7a9f10
-- statement:
--   The P2 M Global Theory Mem Sym Char h A smul right  7e77fe7a9f10 construction uses the P2 M Global Theory Mem Sym Char h A smul right  7e77fe7a9f10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L47-L51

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

theorem P2M_GlobalTheory_Mem_SymChar_hA_smul_right__7e77fe7a9f10 (X : HidaSetting D) (c : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) (x y : VA X.B.I) :
    hA X.B.I x (c • y) = c * hA X.B.I x y := by sorry

alias «GlobalTheory».«Mem».«SymChar».«hA_smul_right'» := P2M_GlobalTheory_Mem_SymChar_hA_smul_right__7e77fe7a9f10
