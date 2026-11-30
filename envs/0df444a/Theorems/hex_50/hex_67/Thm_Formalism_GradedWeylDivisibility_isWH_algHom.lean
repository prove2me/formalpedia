-- Prove2me | Theorems.hex_50.hex_67.Thm_Formalism_GradedWeylDivisibility_isWH_algHom
-- name    : Formalism.GradedWeylDivisibility.isWH_algHom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:28:47.086694+00:00
-- url     : https://prove2.me/theorems/5067dbd6-c5b5-441f-87d4-e9784e3fc98d
-- title:
--   Graded Weyl Divisibility: is WH alg Hom
-- statement:
--   The Graded Weyl Divisibility construction uses the is WH alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LRowstLemmas.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LRowstLemmas.lean#L28-L34

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_ea.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowstLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
variable {R : Type*} [CommRing R] {σ τ M : Type*} [AddCommMonoid M]

theorem Formalism.GradedWeylDivisibility.isWH_algHom (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (w : σ → M) (w' : τ → M)
    (hφ : ∀ v, IsWeightedHomogeneous w' (φ (X v)) (w v)) {f : MvPolynomial σ R} {d : M}
    (hf : IsWeightedHomogeneous w f d) : IsWeightedHomogeneous w' (φ f) d := by sorry
