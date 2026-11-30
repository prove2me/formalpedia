-- Prove2me | Theorems.hex_7d.hex_1a.Thm_LateralTheory_E_H0Lifting_transport
-- name    : LateralTheory.E.H0Lifting.transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:10.008431+00:00
-- url     : https://prove2.me/theorems/7d1a1f18-dcbb-577a-9f49-f2ee5d64746b
-- title:
--   H0 Lifting: transport
-- statement:
--   The H0 Lifting construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L31-L40

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_36.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_H0Lifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Lifting
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.H0Lifting.transport {A D : Type*} [Category A] [Category D] (S : A ⥤ D) (H : D ⥤ A) (η : S ⋙ H ≅ 𝟭 A)
    {X Y Z : A} {M : D} (a : X ⟶ Y) (s : X ⟶ Z) (t : H.obj (S.obj Y) ⟶ H.obj M) (φ : S.obj Z ⟶ M)
    (h : a ≫ η.inv.app Y ≫ t = s ≫ η.inv.app Z ≫ H.map φ) : H.map (S.map a) ≫ t = H.map (S.map s ≫ φ) := by sorry
