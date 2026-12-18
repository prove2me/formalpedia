-- Prove2me | Theorems.hex_51.hex_8b.Thm_GlobalTheory_MapDescent_exists_descend
-- name    : GlobalTheory.MapDescent.exists_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:57:20.916495+00:00
-- url     : https://prove2.me/theorems/518b4645-9501-559b-bdab-4f3b3f09f1a2
-- title:
--   Map Descent: exists descend
-- statement:
--   The Map Descent construction uses the exists descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L41-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L41-L69

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_83.hex_71.Thm_GlobalTheory_ActDescent_exists_descend
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_DescendIso_exists_descend
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_f5.hex_89.Thm_GlobalTheory_GtDescent_exists_descend
import Theorems.hex_99.hex_7b.Thm_GlobalTheory_LinDescent_FunctionsAreInvariants_exists_descend
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_LinDescent_LocTransitive_exists_descend
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_UT_PullDescent_exists_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.MapDescent

theorem GlobalTheory.MapDescent.exists_descend {A A' B M M' N' N : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A B]
    {g : A' →+* B} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M'] [AddCommGroup N'] [Module A' N']
    [AddCommGroup N] [Module B N] (e : A' ⊗[A] M ≃ₗ[A'] M') (F : M' →ₛₗ[g] N) (ι : N' →ₛₗ[g] N)
    (hι : Function.Injective ι) (Y : Set M) (hY : Submodule.span A Y = ⊤) (hF : ∀ y ∈ Y, ∃ z, ι z = F (e (1 ⊗ₜ y))) :
    ∃ f : M' →ₗ[A'] N', ∀ x, ι (f x) = F x := by sorry
