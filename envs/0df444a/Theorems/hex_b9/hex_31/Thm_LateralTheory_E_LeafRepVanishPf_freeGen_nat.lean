-- Prove2me | Theorems.hex_b9.hex_31.Thm_LateralTheory_E_LeafRepVanishPf_freeGen_nat
-- name    : LateralTheory.E.LeafRepVanishPf.freeGen_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:06.865805+00:00
-- url     : https://prove2.me/theorems/b931b32c-ea84-5b1c-9e18-49437914d3c2
-- title:
--   Leaf Rep Vanish Pf: free Gen nat
-- statement:
--   The Leaf Rep Vanish Pf construction uses the free Gen nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L27-L35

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

theorem LateralTheory.E.LeafRepVanishPf.freeGen_nat {P Q : PSh} (φ : P ⟶ Q) (Y : Scheme.{0}) (x : P.obj (op Y)) :
    (((free R).map φ).hom.app (op Y)).hom (freeGen R P Y x) = freeGen R Q Y (φ.app _ x) := by sorry
