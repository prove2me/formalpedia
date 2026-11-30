-- Prove2me | Theorems.hex_87.hex_67.Thm_LateralTheory_E_LeafOneExistsPf_CocycleOfSec_eta_freeMk
-- name    : LateralTheory.E.LeafOneExistsPf.CocycleOfSec.eta_freeMk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:05.053453+00:00
-- url     : https://prove2.me/theorems/87677369-d2af-577b-8aac-4d82da5f8505
-- title:
--   Cocycle Of Sec: eta free Mk
-- statement:
--   The Cocycle Of Sec construction uses the eta free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitExistence/CocycleOfSec.lean#L19-L24

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec

theorem LateralTheory.E.LeafOneExistsPf.CocycleOfSec.eta_freeMk (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (U : Scheme.{0}) (x : Sx E 0 U) :
    ((eta R F E s hs).app (op U)).hom (ModuleCat.freeMk (ULift.up x)) = s U ⟨x⟩ := by sorry
