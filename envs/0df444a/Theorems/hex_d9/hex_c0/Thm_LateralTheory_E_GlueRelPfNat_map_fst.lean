-- Prove2me | Theorems.hex_d9.hex_c0.Thm_LateralTheory_E_GlueRelPfNat_map_fst
-- name    : LateralTheory.E.GlueRelPfNat.map_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:36.389792+00:00
-- url     : https://prove2.me/theorems/d9c0cd6f-15f5-5a51-ac94-d7eb6f9f0012
-- title:
--   Glue Rel Pf Nat: map fst
-- statement:
--   The Glue Rel Pf Nat construction uses the map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfNat.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfNat.lean#L10-L21

import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
import Definitions.hex_bb.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex AlgebraicGeometry LateralTheory.E.E4
  LateralTheory.E.LeafLocStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfNat
variable (R : Type) [CommRing R]

theorem LateralTheory.E.GlueRelPfNat.map_fst {K₁ L₁ K₂ L₂ : Cx R} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) :
    (Cochain.ofHom (mappingCone.map φ₁ φ₂ a b comm)).comp (mappingCone.fst φ₂).1 (zero_add 1) =
      (mappingCone.fst φ₁).1.comp (Cochain.ofHom a) (add_zero 1) := by sorry
