-- Prove2me | Theorems.hex_6c.hex_0d.Thm_P2M_LateralTheory_E_LeafVanWPf_desc___2fcf81211b14
-- name    : P2M_LateralTheory_E_LeafVanWPf_desc___2fcf81211b14
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:56.667115+00:00
-- url     : https://prove2.me/theorems/6c0d21ff-2c47-51ae-8112-62ac46e13425
-- title:
--   P2 M Lateral Theory E Leaf Van WPf desc   2fcf81211b14: P2 M Lateral Theory E Leaf Van WPf desc   2fcf81211b14
-- statement:
--   The P2 M Lateral Theory E Leaf Van WPf desc   2fcf81211b14 construction uses the P2 M Lateral Theory E Leaf Van WPf desc   2fcf81211b14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L12-L15

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_e5.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanWPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVan0Pf
variable {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ} (φ : K ⟶ L) [HomologicalComplex.HasHomotopyCofiber φ]

theorem P2M_LateralTheory_E_LeafVanWPf_desc___2fcf81211b14 {n m : ℤ} (α : Cochain K M m) (β : Cochain L M n) (h : m + 1 = n) (n' : ℤ) (hn' : n + 1 = n') :
    δ n n' (mappingCone.descCochain φ α β h) =
      mappingCone.descCochain φ (δ m n α + n'.negOnePow • (Cochain.ofHom φ).comp β (zero_add n)) (δ n n' β) hn' := by sorry

alias «LateralTheory».«E».«LeafVanWPf».«desc_δ» := P2M_LateralTheory_E_LeafVanWPf_desc___2fcf81211b14
