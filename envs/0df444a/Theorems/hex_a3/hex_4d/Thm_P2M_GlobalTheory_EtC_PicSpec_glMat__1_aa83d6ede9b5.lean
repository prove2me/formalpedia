-- Prove2me | Theorems.hex_a3.hex_4d.Thm_P2M_GlobalTheory_EtC_PicSpec_glMat__1_aa83d6ede9b5
-- name    : P2M_GlobalTheory_EtC_PicSpec_glMat__1_aa83d6ede9b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:53.255321+00:00
-- url     : https://prove2.me/theorems/a34d9d3e-8b47-55e0-9ad2-d0469b81cad7
-- title:
--   P2 M Global Theory Et C Pic Spec gl Mat  1 aa83d6ede9b5: P2 M Global Theory Et C Pic Spec gl Mat  1 aa83d6ede9b5
-- statement:
--   The P2 M Global Theory Et C Pic Spec gl Mat  1 aa83d6ede9b5 construction uses the P2 M Global Theory Et C Pic Spec gl Mat  1 aa83d6ede9b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneralLinearGroupDetMapFinOne.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneralLinearGroupDetMapFinOne.lean#L57-L64

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicSpec

theorem P2M_GlobalTheory_EtC_PicSpec_glMat__1_aa83d6ede9b5 {U : Scheme.{0}} (y : Sx (ofCat (glCat 1)) 2 U) :
    glMat (((ofCat (glCat 1)).δ 1).app (op U) y) =
      glMat (((ofCat (glCat 1)).δ 0).app (op U) y) * glMat (((ofCat (glCat 1)).δ 2).app (op U) y) := by sorry

alias «GlobalTheory».«EtC».«PicSpec».«glMat_δ1» := P2M_GlobalTheory_EtC_PicSpec_glMat__1_aa83d6ede9b5
