-- Prove2me | Theorems.hex_b5.hex_7b.Thm_UpperTheory_GalC_Alg_map_sum_le
-- name    : UpperTheory.GalC.Alg.map_sum_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:01.039851+00:00
-- url     : https://prove2.me/theorems/b57b03dd-c62d-41a8-ac24-7da25b0d5f98
-- title:
--   Alg: map sum le
-- statement:
--   The Alg construction uses the map sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L100-L112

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

theorem UpperTheory.GalC.Alg.map_sum_le (Y : Set X) (Y' : Set S) (h : ∀ x : S, x.1 ∈ Y → x ∈ Y') {v : FractionRing O ⊗[O] M}
    (hv : v ∈ ⨆ x ∈ Y, heckeEig T act x) : qK T act S v ∈ ⨆ x ∈ Y', heckeEig (cutT T S) (cutAct T act S) x := by sorry
