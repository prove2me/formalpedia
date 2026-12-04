-- Prove2me | Theorems.hex_5f.hex_c8.Thm_GlobalTheory_FieldPair_PolyTower_sect_algebraMap
-- name    : GlobalTheory.FieldPair.PolyTower.sect_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:02.158997+00:00
-- url     : https://prove2.me/theorems/5fc84bea-4dd8-5029-8e09-45c290e4e63a
-- title:
--   Poly Tower: sect algebra Map
-- statement:
--   The Poly Tower construction uses the sect algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L62-L64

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

theorem GlobalTheory.FieldPair.PolyTower.sect_algebraMap (x : MvPolynomial (Fin r) R) :
    sect R r (algebraMap _ (topRing R r) x) = MvPolynomial.constantCoeff x := by sorry
