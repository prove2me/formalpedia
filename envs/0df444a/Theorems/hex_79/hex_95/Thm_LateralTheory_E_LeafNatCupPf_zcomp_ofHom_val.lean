-- Prove2me | Theorems.hex_79.hex_95.Thm_LateralTheory_E_LeafNatCupPf_zcomp_ofHom_val
-- name    : LateralTheory.E.LeafNatCupPf.zcomp_ofHom_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:25.653885+00:00
-- url     : https://prove2.me/theorems/7995670e-a55e-45d6-92ba-47fa9db4bc8f
-- title:
--   Leaf Nat Cup Pf: zcomp of Hom val
-- statement:
--   The Leaf Nat Cup Pf construction uses the zcomp of Hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L64-L66

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_63.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatCupPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatCupPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafNatCupPf.zcomp_ofHom_val {E E' : Spc} (f : E ⟶ E') {I : Cx R} {n : ℤ} (z : Cocycle ((chains R).obj E') I n) :
    (zcomp (Cocycle.ofHom ((chains R).map f)) z (zero_add n)).1 = (Cochain.ofHom ((chains R).map f)).comp z.1 (zero_add n) := by sorry
