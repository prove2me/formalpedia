-- Prove2me | Theorems.hex_8d.hex_e7.Thm_P2M_LateralTheory_E_LeafVanWPf_units_mul_self__e3d5ab513d11
-- name    : P2M_LateralTheory_E_LeafVanWPf_units_mul_self__e3d5ab513d11
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:31.188373+00:00
-- url     : https://prove2.me/theorems/8de79b69-7c74-514e-8fc6-6c67a3c34573
-- title:
--   P2 M Lateral Theory E Leaf Van WPf units mul self  e3d5ab513d11: P2 M Lateral Theory E Leaf Van WPf units mul self  e3d5ab513d11
-- statement:
--   The P2 M Lateral Theory E Leaf Van WPf units mul self  e3d5ab513d11 construction uses the P2 M Lateral Theory E Leaf Van WPf units mul self  e3d5ab513d11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L25-L25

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

theorem P2M_LateralTheory_E_LeafVanWPf_units_mul_self__e3d5ab513d11 (u : ℤˣ) : u * u = 1 := by sorry

alias «LateralTheory».«E».«LeafVanWPf».«units_mul_self'» := P2M_LateralTheory_E_LeafVanWPf_units_mul_self__e3d5ab513d11
