-- Prove2me | Theorems.hex_c1.hex_d3.Thm_GlobalTheory_MixedLocalChains_isFrob_cokernel_smulHom_pow
-- name    : GlobalTheory.MixedLocalChains.isFrob_cokernel_smulHom_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:00.005992+00:00
-- url     : https://prove2.me/theorems/c1d39fd4-b89a-5cd1-ab64-f6ef00accb83
-- title:
--   Mixed Local Chains: is Frob cokernel smul Hom pow
-- statement:
--   The Mixed Local Chains construction uses the is Frob cokernel smul Hom pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobCokernelSmulHomPow.lean#L80-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobCokernelSmulHomPow.lean#L80-L103

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains
open GlobalTheory.MixedLocalChains.FrobQuot

theorem GlobalTheory.MixedLocalChains.isFrob_cokernel_smulHom_pow : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ)
    [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (f : Γ(B.X, ⊤)), f ^ p ∣ (p : Γ(B.X, ⊤)) →
    IsFrob p (cokernel (GlobalTheory.smulHom (GlobalTheory.QCoh.structureModule B.X) f))
      (cokernel (GlobalTheory.smulHom (GlobalTheory.QCoh.structureModule B.X) (f ^ p))) := by sorry
