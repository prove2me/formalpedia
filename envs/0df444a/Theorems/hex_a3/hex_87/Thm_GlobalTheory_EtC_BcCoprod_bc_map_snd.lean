-- Prove2me | Theorems.hex_a3.hex_87.Thm_GlobalTheory_EtC_BcCoprod_bc_map_snd
-- name    : GlobalTheory.EtC.BcCoprod.bc_map_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:49:48.196258+00:00
-- url     : https://prove2.me/theorems/a387b90e-eeb8-58b4-8c6a-6c55306d6843
-- title:
--   Bc Coprod: bc map snd
-- statement:
--   The Bc Coprod construction uses the bc map snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyBaseChangeCoprodBijective.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyBaseChangeCoprodBijective.lean#L15-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafPresheafOverCoproductEqSumStatement
import Definitions.hex_9e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyLevelwiseCoproductBijectiveStatement
import Definitions.hex_26.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyBaseChangeCoprodBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.BcCoprod

theorem GlobalTheory.EtC.BcCoprod.bc_map_snd {E : Spc} {S : Scheme.{0}} (p : E ⟶ sch.obj S) {V U : Over S} (g : V ⟶ U) :
    (bc p).map g ≫ (pullback.snd p (sch.map U.hom) : (bc p).obj U ⟶ _) = pullback.snd p (sch.map V.hom) ≫ sch.map g.left := by sorry
