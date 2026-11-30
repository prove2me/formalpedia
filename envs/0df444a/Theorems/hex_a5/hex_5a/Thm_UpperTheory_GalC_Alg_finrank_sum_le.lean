-- Prove2me | Theorems.hex_a5.hex_5a.Thm_UpperTheory_GalC_Alg_finrank_sum_le
-- name    : UpperTheory.GalC.Alg.finrank_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:09:30.721712+00:00
-- url     : https://prove2.me/theorems/a55aa9f5-1c60-4903-9601-0fa9ea969699
-- title:
--   Alg: finrank sum le
-- statement:
--   The Alg construction uses the finrank sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L115-L122

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
omit [Fintype X]

theorem UpperTheory.GalC.Alg.finrank_sum_le [Module.Finite O M] (Z : Finset X) :
    Module.finrank (FractionRing O) ↥(⨆ x ∈ (Z : Set X), heckeEig T act x) ≤ ∑ x ∈ Z, heckeMult T act x := by sorry
