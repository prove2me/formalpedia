-- Prove2me | Theorems.hex_99.hex_5a.Thm_GlobalTheory_LocalLefschetz_depth_three
-- name    : GlobalTheory.LocalLefschetz.depth_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:32:04.734434+00:00
-- url     : https://prove2.me/theorems/995ac093-3ddb-59df-a328-b471474ce7de
-- title:
--   Local Lefschetz: depth three
-- statement:
--   The Local Lefschetz construction uses the depth three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthGeThreeFiniteEtalePuncturedRegular.lean#L38-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthGeThreeFiniteEtalePuncturedRegular.lean#L38-L158

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_5f.hex_be.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_Bridge
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosStatement
import Definitions.hex_ba.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingleton
import Definitions.hex_eb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePuncturedStatement
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimesStatement
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrumStatement
import Definitions.hex_f3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLiftStatement
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePuncturedStatement
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveAndSaturatedOfInjectiveModRegularStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelTorsionOfFiniteLengthModElementStatement
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLengthCokerOfEtalePuncturedSpectrumStatement
import Definitions.hex_c2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocalStatement
import Definitions.hex_47.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.LocalLefschetz

theorem GlobalTheory.LocalLefschetz.depth_three : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsAdicComplete (maximalIdeal R) R → 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ∉ maximalIdeal R ^ 2 → ∀ [IsLocalRing (R ⧸ Ideal.span {f})], GlobalTheory.PurityFree (R ⧸ Ideal.span {f}) → ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], ReciprocityTheory.CA.ModDepthGE R A 2 → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ReciprocityTheory.CA.ModDepthGE R A 3 := by sorry
