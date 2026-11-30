-- Prove2me | Theorems.hex_c5.hex_83.Thm_P2M_GlobalTheory_GamMul_Hom_det_dg__fef5dba9ddf3
-- name    : P2M_GlobalTheory_GamMul_Hom_det_dg__fef5dba9ddf3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:09.124342+00:00
-- url     : https://prove2.me/theorems/c58345f9-3ac6-51fb-9a50-1a1e9462dd2b
-- title:
--   P2 M Global Theory Gam Mul Hom det dg  fef5dba9ddf3: P2 M Global Theory Gam Mul Hom det dg  fef5dba9ddf3
-- statement:
--   The P2 M Global Theory Gam Mul Hom det dg  fef5dba9ddf3 construction uses the P2 M Global Theory Gam Mul Hom det dg  fef5dba9ddf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L107-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentDetOneAndTrivial.lean#L107-L136

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Hom
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_GamMul_Hom_det_dg__fef5dba9ddf3 (n o : ℕ) {p : ℕ} (hp : o + p ≤ n) (g : GL (Fin p) R) :
    GeneralLinearGroup.det (dg n o g) = GeneralLinearGroup.det g := by sorry

alias «GlobalTheory».«GamMul».«Hom».«det_dg'» := P2M_GlobalTheory_GamMul_Hom_det_dg__fef5dba9ddf3
