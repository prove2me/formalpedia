-- Prove2me | Theorems.hex_ab.hex_61.Thm_GroundTheory_Global_isAlgebraic_coeffs
-- name    : GroundTheory.Global.isAlgebraic_coeffs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:14.746565+00:00
-- url     : https://prove2.me/theorems/ab61c8c5-69cc-5308-826f-67f6f1f378c0
-- title:
--   Global: is Algebraic coeffs
-- statement:
--   The Global construction uses the is Algebraic coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean#L105-L119

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isAlgebraic_coeffs [DecidableEq Ω] {r : RatFunc Ω}
    (h : ∀ g : Ω ≃ₐ[algebraicClosure F Ω] Ω,
      galFF E (g.restrictScalars F) (ratEmb (E.baseChange Ω) r) = ratEmb (E.baseChange Ω) r) :
    ∀ c ∈ r.num.coeffs ∪ r.denom.coeffs, IsAlgebraic F c := by sorry
