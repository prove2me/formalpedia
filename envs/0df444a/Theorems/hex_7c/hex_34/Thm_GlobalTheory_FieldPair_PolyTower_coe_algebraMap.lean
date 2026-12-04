-- Prove2me | Theorems.hex_7c.hex_34.Thm_GlobalTheory_FieldPair_PolyTower_coe_algebraMap
-- name    : GlobalTheory.FieldPair.PolyTower.coe_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:04.633958+00:00
-- url     : https://prove2.me/theorems/7c34a79b-888f-5fff-b244-bf49e7132fbd
-- title:
--   Poly Tower: coe algebra Map
-- statement:
--   The Poly Tower construction uses the coe algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L47-L49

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

theorem GlobalTheory.FieldPair.PolyTower.coe_algebraMap (x : MvPolynomial (Fin r) R) :
    ((algebraMap _ (topRing R r) x : topRing R r) : FractionRing (MvPolynomial (Fin r) R)) =
      algebraMap _ _ x := by sorry
