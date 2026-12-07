-- Prove2me | Theorems.hex_ca.hex_50.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_fromBlocks__7ffcc7df8ee6
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_incM_fromBlocks__7ffcc7df8ee6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:16.413149+00:00
-- url     : https://prove2.me/theorems/ca504962-e7b9-54f5-8d22-18bfd245d91e
-- title:
--   P2 M Global Theory Doubled Plane Emb inc M from Blocks  7ffcc7df8ee6: P2 M Global Theory Doubled Plane Emb inc M from Blocks  7ffcc7df8ee6
-- statement:
--   The P2 M Global Theory Doubled Plane Emb inc M from Blocks  7ffcc7df8ee6 construction uses the P2 M Global Theory Doubled Plane Emb inc M from Blocks  7ffcc7df8ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L463-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L463-L465

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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

theorem P2M_GlobalTheory_DoubledPlaneEmb_incM_fromBlocks__7ffcc7df8ee6 {a b c d : Type} (P : Matrix a c E) (Q : Matrix a d E) (R : Matrix b c E) (S : Matrix b d E) :
    incM F (fromBlocks P Q R S) = fromBlocks (incM F P) (incM F Q) (incM F R) (incM F S) := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«incM_fromBlocks'» := P2M_GlobalTheory_DoubledPlaneEmb_incM_fromBlocks__7ffcc7df8ee6
