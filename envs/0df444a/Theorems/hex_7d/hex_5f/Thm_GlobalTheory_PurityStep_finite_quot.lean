-- Prove2me | Theorems.hex_7d.hex_5f.Thm_GlobalTheory_PurityStep_finite_quot
-- name    : GlobalTheory.PurityStep.finite_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:48.041278+00:00
-- url     : https://prove2.me/theorems/7d5fc6db-43fb-5dc8-a6ad-e360e4e3fa41
-- title:
--   Purity Step: finite quot
-- statement:
--   The Purity Step construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfEtalePunctured.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfEtalePunctured.lean#L18-L19

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorQuotientSmulTopOfFree
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_52.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocalStatement
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegularStatement
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosStatement
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingletonStatement
import Definitions.hex_eb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePuncturedStatement
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocalStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityStep

theorem GlobalTheory.PurityStep.finite_quot (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A] (f : R) : Module.Finite (R ⧸ Ideal.span {f}) (A ⧸ (Ideal.span {f}).map (algebraMap R A)) := by sorry
