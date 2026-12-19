-- Prove2me | Theorems.hex_bf.hex_4a.Thm_GlobalTheory_ThK_LemF_infInvA_holds
-- name    : GlobalTheory.ThK.LemF.infInvA_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:20:03.106243+00:00
-- url     : https://prove2.me/theorems/bf4ae630-7b60-54c7-8433-c4b3ba55916e
-- title:
--   Lem F: inf Inv A holds
-- statement:
--   The Lem F construction uses the inf Inv A holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteInvarianceFirstOfPublished.lean#L20-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteInvarianceFirstOfPublished.lean#L20-L111

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
import Definitions.hex_eb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegralStatement
import Definitions.hex_59.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfoldStatement
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Definitions.hex_ed.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartCompareStatement
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerTer
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqualStatement
import Definitions.hex_32.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionArchimedeanStatement
import Definitions.hex_52.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProductStatement
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceFirstOfPublished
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF

theorem GlobalTheory.ThK.LemF.infInvA_holds : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.InfInvA := by sorry
