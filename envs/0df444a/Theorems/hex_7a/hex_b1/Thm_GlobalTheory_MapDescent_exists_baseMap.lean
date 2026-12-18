-- Prove2me | Theorems.hex_7a.hex_b1.Thm_GlobalTheory_MapDescent_exists_baseMap
-- name    : GlobalTheory.MapDescent.exists_baseMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:00:37.43707+00:00
-- url     : https://prove2.me/theorems/7ab19bab-cf1a-528e-af34-8e2f22ff5c69
-- title:
--   Map Descent: exists base Map
-- statement:
--   The Map Descent construction uses the exists base Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L20-L39

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.MapDescent.exists_baseMap {A A' B M M' : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A B]
    (g : A' →+* B) (hg : ∀ a, g (algebraMap A A' a) = algebraMap A B a) [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A' M'] (e : A' ⊗[A] M ≃ₗ[A'] M') : ∃ l : M' →ₛₗ[g] B ⊗[A] M, ∀ y, l (e (1 ⊗ₜ y)) = 1 ⊗ₜ y := by sorry
