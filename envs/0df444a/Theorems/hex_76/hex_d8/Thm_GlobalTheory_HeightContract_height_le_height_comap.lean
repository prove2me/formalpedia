-- Prove2me | Theorems.hex_76.hex_d8.Thm_GlobalTheory_HeightContract_height_le_height_comap
-- name    : GlobalTheory.HeightContract.height_le_height_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:59.106142+00:00
-- url     : https://prove2.me/theorems/76d891bf-c5df-4ed4-a400-5029f0f187e7
-- title:
--   Height Contract: height le height comap
-- statement:
--   The Height Contract construction uses the height le height comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeHeightComapFiniteType.lean#L16-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeHeightComapFiniteType.lean#L16-L89

import Mathlib
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_ec.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightContract

theorem GlobalTheory.HeightContract.height_le_height_comap : ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.FiniteType R S] [Algebra.IsAlgebraic R S]
    (q : Ideal S) [q.IsPrime], q.height ≤ (q.comap (algebraMap R S)).height := by sorry
