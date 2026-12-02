-- Prove2me | Theorems.hex_59.hex_fd.Thm_GlobalTheory_EtC_BcCoprod_bc_map_fst
-- name    : GlobalTheory.EtC.BcCoprod.bc_map_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:49:50.488377+00:00
-- url     : https://prove2.me/theorems/59fd7f78-4ae0-570c-88ef-9cd7e6be0640
-- title:
--   Bc Coprod: bc map fst
-- statement:
--   The Bc Coprod construction uses the bc map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyBaseChangeCoprodBijective.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyBaseChangeCoprodBijective.lean#L10-L13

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

theorem GlobalTheory.EtC.BcCoprod.bc_map_fst {E : Spc} {S : Scheme.{0}} (p : E ⟶ sch.obj S) {V U : Over S} (g : V ⟶ U) :
    (bc p).map g ≫ (pullback.fst p (sch.map U.hom) : (bc p).obj U ⟶ E) = pullback.fst p (sch.map V.hom) := by sorry
