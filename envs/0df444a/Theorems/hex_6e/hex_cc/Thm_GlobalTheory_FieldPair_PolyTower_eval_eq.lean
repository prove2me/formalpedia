-- Prove2me | Theorems.hex_6e.hex_cc.Thm_GlobalTheory_FieldPair_PolyTower_eval_eq
-- name    : GlobalTheory.FieldPair.PolyTower.eval_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:07.273022+00:00
-- url     : https://prove2.me/theorems/6ecce523-8d17-52ee-adf7-dc86284a0aaa
-- title:
--   Poly Tower: eval eq
-- statement:
--   The Poly Tower construction uses the eval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L66-L70

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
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
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
open GlobalTheory.FieldPair.PolyTower
variable (R : Subring K) [IsLocalRing R] (r : ℕ)

theorem GlobalTheory.FieldPair.PolyTower.eval_eq : MvPolynomial.eval₂Hom (incl R r) (coord R r) =
    algebraMap (MvPolynomial (Fin r) R) (topRing R r) := by sorry
