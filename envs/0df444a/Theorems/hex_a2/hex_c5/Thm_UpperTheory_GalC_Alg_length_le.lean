-- Prove2me | Theorems.hex_a2.hex_c5.Thm_UpperTheory_GalC_Alg_length_le
-- name    : UpperTheory.GalC.Alg.length_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:26.525056+00:00
-- url     : https://prove2.me/theorems/a2c585a9-7b5e-5108-ad82-f92dbdafeb99
-- title:
--   Alg: length le
-- statement:
--   The Alg construction uses the length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L186-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L186-L292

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
set_option maxHeartbeats 1000000
include hs

theorem UpperTheory.GalC.Alg.length_le [IsPrincipalIdealRing O] [Module.Finite O M] (Z : Finset X) (Y' : Set S) (hY : ∀ x : S, x ∈ Y' ↔ x.1 ∈ Z)
    (α : Module.End O M) (A : O) (hA : A ≠ 0)
    (h1 : ∀ x ∈ Z, ∀ u ∈ heckeEig T act x, α.baseChange (FractionRing O) u = A • u)
    (h0 : ∀ x, x ∉ S → ∀ u ∈ heckeEig T act x, α.baseChange (FractionRing O) u = 0) :
    Module.length O (↥(upL T act (Z : Set X)) ⧸ (lowL T act (Z : Set X)).comap (upL T act (Z : Set X)).subtype) ≤
      Module.length O (↥(upL (cutT T S) (cutAct T act S) Y') ⧸
        (lowL (cutT T S) (cutAct T act S) Y').comap (upL (cutT T S) (cutAct T act S) Y').subtype) +
      (∑ x ∈ Z, heckeMult T act x : ℕ) * Module.length O (O ⧸ Ideal.span {A}) := by sorry
