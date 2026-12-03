-- Prove2me | Theorems.hex_64.hex_ae.Thm_GroundTheory_Global_exists_isomorphism_of_degree_eq
-- name    : GroundTheory.Global.exists_isomorphism_of_degree_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T00:59:46.384048+00:00
-- url     : https://prove2.me/theorems/64ae74be-cd06-5405-84b2-b641859387ab
-- title:
--   Global: exists isomorphism of degree eq
-- statement:
--   The Global construction uses the exists isomorphism of degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L111-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobeniusFactor.lean#L111-L127

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]

theorem GroundTheory.Global.exists_isomorphism_of_degree_eq (φ : Isogeny E E')
    (hφ : isogenyPullback φ (invariantDifferential E') = 0) (hdeg : φ.degree = p) :
    ∃ ψ : Isogeny (frobeniusTwist E p) E', φ = ψ.comp (frobeniusIsogeny E p) ∧ ψ.degree = 1 ∧
      Function.Bijective ψ.comap ∧
      (dualOver ψ).comp ψ = mulIsogeny (frobeniusTwist E p) 1 one_ne_zero ∧
      ψ.comp (dualOver ψ) = mulIsogeny E' 1 one_ne_zero := by sorry
