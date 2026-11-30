-- Prove2me | Theorems.hex_97.hex_57.Thm_LateralTheory_E_LeafRepVanishPf_chains_f
-- name    : LateralTheory.E.LeafRepVanishPf.chains_f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:07.438301+00:00
-- url     : https://prove2.me/theorems/9757f210-15fe-5ba2-9276-a4871f3da844
-- title:
--   Leaf Rep Vanish Pf: chains f
-- statement:
--   The Leaf Rep Vanish Pf construction uses the chains f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L23-L25

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafRepVanishPf.chains_f (E E' : Spc) (f : E ⟶ E') (N : ℕ) :
    ((chains R).map f).f (-(N : ℤ)) = (chainsXIso R E N).hom ≫ (free R).map (f.app (op (SimplexCategory.mk N))) ≫ (chainsXIso R E' N).inv := by sorry
