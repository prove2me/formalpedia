-- Prove2me | Theorems.hex_7b.hex_df.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_mul__c4b73e98cf89
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_incM_mul__c4b73e98cf89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:16.639903+00:00
-- url     : https://prove2.me/theorems/7bdfddad-fec8-5aeb-9d4e-59e52a5d3180
-- title:
--   P2 M Global Theory Doubled Plane Emb inc M mul  c4b73e98cf89: P2 M Global Theory Doubled Plane Emb inc M mul  c4b73e98cf89
-- statement:
--   The P2 M Global Theory Doubled Plane Emb inc M mul  c4b73e98cf89 construction uses the P2 M Global Theory Doubled Plane Emb inc M mul  c4b73e98cf89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L439-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L439-L440

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_DoubledPlaneEmb_incM_mul__c4b73e98cf89 {a b d : Type} [Fintype b] (M : Matrix a b E) (N : Matrix b d E) :
    incM F (M * N) = incM F M * incM F N := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«incM_mul'» := P2M_GlobalTheory_DoubledPlaneEmb_incM_mul__c4b73e98cf89
