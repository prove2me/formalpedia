-- Prove2me | Theorems.hex_50.hex_93.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_zero__532caa8a8e99
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_incM_zero__532caa8a8e99
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:30.156261+00:00
-- url     : https://prove2.me/theorems/50937e3b-d637-51b1-9e79-0f11c3fcf6c8
-- title:
--   P2 M Global Theory Doubled Plane Emb inc M zero  532caa8a8e99: P2 M Global Theory Doubled Plane Emb inc M zero  532caa8a8e99
-- statement:
--   The P2 M Global Theory Doubled Plane Emb inc M zero  532caa8a8e99 construction uses the P2 M Global Theory Doubled Plane Emb inc M zero  532caa8a8e99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L447-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L447-L447

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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

theorem P2M_GlobalTheory_DoubledPlaneEmb_incM_zero__532caa8a8e99 {a b : Type} : incM F (0 : Matrix a b E) = 0 := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«incM_zero'» := P2M_GlobalTheory_DoubledPlaneEmb_incM_zero__532caa8a8e99
