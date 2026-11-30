-- Prove2me | Theorems.hex_4d.hex_d9.Thm_LateralTheory_E_LeafNatCupPf_chainsXIso_inv_map
-- name    : LateralTheory.E.LeafNatCupPf.chainsXIso_inv_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:58.214535+00:00
-- url     : https://prove2.me/theorems/4dd90039-5569-5714-bf53-fc9aa29becce
-- title:
--   Leaf Nat Cup Pf: chains XIso inv map
-- statement:
--   The Leaf Nat Cup Pf construction uses the chains XIso inv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatCupPf.lean#L12-L21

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

theorem LateralTheory.E.LeafNatCupPf.chainsXIso_inv_map {E E' : Spc} (f : E ⟶ E') (p : ℕ) :
    (chainsXIso R E p).inv ≫ ((chains R).map f).f (-(p : ℤ)) =
      (free R).map (f.app (op (SimplexCategory.mk p))) ≫ (chainsXIso R E' p).inv := by sorry
