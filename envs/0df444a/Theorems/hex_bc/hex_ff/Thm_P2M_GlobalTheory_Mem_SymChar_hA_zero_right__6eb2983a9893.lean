-- Prove2me | Theorems.hex_bc.hex_ff.Thm_P2M_GlobalTheory_Mem_SymChar_hA_zero_right__6eb2983a9893
-- name    : P2M_GlobalTheory_Mem_SymChar_hA_zero_right__6eb2983a9893
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:17:42.197489+00:00
-- url     : https://prove2.me/theorems/bcffdddd-a5b1-5787-8976-3bea15b10609
-- title:
--   P2 M Global Theory Mem Sym Char h A zero right  6eb2983a9893: P2 M Global Theory Mem Sym Char h A zero right  6eb2983a9893
-- statement:
--   The P2 M Global Theory Mem Sym Char h A zero right  6eb2983a9893 construction uses the P2 M Global Theory Mem Sym Char h A zero right  6eb2983a9893 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OtherInstanceCharacterEqPsiSymmetricArgument.lean#L57-L58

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

theorem P2M_GlobalTheory_Mem_SymChar_hA_zero_right__6eb2983a9893 (X : HidaSetting D) (x : VA X.B.I) : hA X.B.I x 0 = 0 := by sorry

alias «GlobalTheory».«Mem».«SymChar».«hA_zero_right'» := P2M_GlobalTheory_Mem_SymChar_hA_zero_right__6eb2983a9893
