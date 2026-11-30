-- Prove2me | Theorems.hex_6e.hex_16.Thm_LateralTheory_E_LeafCochainVanishPf_free_ext_zero
-- name    : LateralTheory.E.LeafCochainVanishPf.free_ext_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:11.141195+00:00
-- url     : https://prove2.me/theorems/6e162b12-a795-4a8c-b979-aca0b1763830
-- title:
--   Leaf Cochain Vanish Pf: free ext zero
-- statement:
--   The Leaf Cochain Vanish Pf construction uses the free ext zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCochainVanishPf.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCochainVanishPf.lean#L11-L19

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
import Definitions.hex_9f.hex_b9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCochainVanishPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafCochainVanishPf.free_ext_zero (P : PSh) (G : Shv R) (φ : (free R).obj P ⟶ G)
    (h : ∀ (U : Scheme.{0}) (x : P.obj (op U)), (φ.hom.app (op U)).hom (freeGen R P U x) = 0) : φ = 0 := by sorry
