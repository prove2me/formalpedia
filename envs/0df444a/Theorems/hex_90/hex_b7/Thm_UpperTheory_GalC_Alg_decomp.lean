-- Prove2me | Theorems.hex_90.hex_b7.Thm_UpperTheory_GalC_Alg_decomp
-- name    : UpperTheory.GalC.Alg.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:36.561805+00:00
-- url     : https://prove2.me/theorems/90b72fb9-3b82-4924-a36a-cf5bfc4672fa
-- title:
--   Alg: decomp
-- statement:
--   The Alg construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L36-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L36-L67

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
include hs

theorem UpperTheory.GalC.Alg.decomp : ∃ (f : X → T) (d : O), d ≠ 0 ∧ (∀ x y, y ≠ x → (f x : X → O) y = 0) ∧
    ∀ v : FractionRing O ⊗[O] M, d • v = ∑ x, (act (f x)).baseChange (FractionRing O) v := by sorry
