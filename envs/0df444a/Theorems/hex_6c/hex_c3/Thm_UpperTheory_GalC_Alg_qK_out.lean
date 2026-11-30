-- Prove2me | Theorems.hex_6c.hex_c3.Thm_UpperTheory_GalC_Alg_qK_out
-- name    : UpperTheory.GalC.Alg.qK_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:47.243331+00:00
-- url     : https://prove2.me/theorems/6cc31cab-1dd0-43cb-84f5-d198b1e327f4
-- title:
--   Alg: q K out
-- statement:
--   The Alg construction uses the q K out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L191-L196

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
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
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs

theorem UpperTheory.GalC.Alg.qK_out {x : X} (hx : x ∉ S) {v : FractionRing O ⊗[O] M} (hv : v ∈ heckeEig T act x) : qK T act S v = 0 := by sorry
