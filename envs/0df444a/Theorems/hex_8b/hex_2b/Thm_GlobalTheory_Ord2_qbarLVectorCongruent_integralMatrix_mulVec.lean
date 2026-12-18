-- Prove2me | Theorems.hex_8b.hex_2b.Thm_GlobalTheory_Ord2_qbarLVectorCongruent_integralMatrix_mulVec
-- name    : GlobalTheory.Ord2.qbarLVectorCongruent_integralMatrix_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:52:07.083735+00:00
-- url     : https://prove2.me/theorems/8b2baff6-70df-5c39-bfaf-d026c6ab2d18
-- title:
--   Ord2: qbar LVector Congruent integral Matrix mul Vec
-- statement:
--   The Ord2 construction uses the qbar LVector Congruent integral Matrix mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LimitOfApproximateCocycles.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LimitOfApproximateCocycles.lean#L7-L19

import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_a4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LimitOfApproximateCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.qbarLVectorCongruent_integralMatrix_mulVec {l : ℕ} [Fact l.Prime] (c : Coef l) (M : Matrix (Fin 2) (Fin 2) (Qbar l))
    (hM : ∀ i j, M i j ∈ c.O) {n : ℕ} {v w : Fin 2 → Qbar l} (h : Cv n v w) :
    Cv n (M *ᵥ v) (M *ᵥ w) := by sorry
