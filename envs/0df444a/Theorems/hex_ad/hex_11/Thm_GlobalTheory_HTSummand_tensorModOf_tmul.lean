-- Prove2me | Theorems.hex_ad.hex_11.Thm_GlobalTheory_HTSummand_tensorModOf_tmul
-- name    : GlobalTheory.HTSummand.tensorModOf_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:53.875386+00:00
-- url     : https://prove2.me/theorems/ad11a096-22e9-450d-98f2-0be3bf3650b3
-- title:
--   HTSummand: tensor Mod Of tmul
-- statement:
--   The HTSummand construction uses the tensor Mod Of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorModOfTmul.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorModOfTmul.lean#L39-L41

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTSummand
variable {R' : Type} [CommRing R'] {I : Ideal R'} {S : Scheme.{0}}

theorem GlobalTheory.HTSummand.tensorModOf_tmul {C H B : Type*} [CommRing C] [AddCommGroup H] [Module C H] [CommRing B]
    (ρ : B →+* Module.End C H) (r : C) (x : B) (h : H) :
    (letI := tensorModOf ρ; (r ⊗ₜ[ℤ] x : C ⊗[ℤ] B) • h) = r • ρ x h := by sorry
