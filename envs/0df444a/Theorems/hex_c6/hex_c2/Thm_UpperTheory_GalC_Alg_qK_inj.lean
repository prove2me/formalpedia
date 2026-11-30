-- Prove2me | Theorems.hex_c6.hex_c2.Thm_UpperTheory_GalC_Alg_qK_inj
-- name    : UpperTheory.GalC.Alg.qK_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:05.488164+00:00
-- url     : https://prove2.me/theorems/c6c29d70-6307-5d1e-88a6-faa4dcdadb3b
-- title:
--   Alg: q K inj
-- statement:
--   The Alg construction uses the q K inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L198-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L198-L202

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

theorem UpperTheory.GalC.Alg.qK_inj {x : S} {v : FractionRing O ⊗[O] M} (hv : v ∈ heckeEig T act x.1) (h : qK T act S v = 0) : v = 0 := by sorry
