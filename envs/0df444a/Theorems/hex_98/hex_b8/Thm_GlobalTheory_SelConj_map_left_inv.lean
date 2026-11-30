-- Prove2me | Theorems.hex_98.hex_b8.Thm_GlobalTheory_SelConj_map_left_inv
-- name    : GlobalTheory.SelConj.map_left_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:58.809935+00:00
-- url     : https://prove2.me/theorems/98b88ae0-b1b7-4586-88b5-b185b9175c39
-- title:
--   Sel Conj: map left inv
-- statement:
--   The Sel Conj construction uses the map left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L122-L129

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem GlobalTheory.SelConj.map_left_inv (rho rho' : Representation R G M) (u u' : M →ₗ[R] M) (hu : Continuous u)
    (hu' : Continuous u') (he : ∀ g m, u (rho g m) = rho' g (u m))
    (he' : ∀ g m, u' (rho' g m) = rho g (u' m)) (hi : ∀ m, u' (u m) = m) (x : H1 rho) :
    mapH1 rho' rho u' hu' he' (mapH1 rho rho' u hu he x) = x := by sorry
