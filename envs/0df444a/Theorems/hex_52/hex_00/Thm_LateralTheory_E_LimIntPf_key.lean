-- Prove2me | Theorems.hex_52.hex_00.Thm_LateralTheory_E_LimIntPf_key
-- name    : LateralTheory.E.LimIntPf.key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:37.922438+00:00
-- url     : https://prove2.me/theorems/52008c46-66f3-5d89-a4c2-e4d61dfcd8bf
-- title:
--   Lim Int Pf: key
-- statement:
--   The Lim Int Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L8-L13

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_e7.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LimIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.CoverCut
open LateralTheory LateralTheory.E LateralTheory.E.LimIntPf

theorem LateralTheory.E.LimIntPf.key {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hw : f ≫ g = h) (U : Z.Opens) (V₁ : Y.Opens)
    (W₁ W : X.Opens) (e1 : V₁ ≤ g ⁻¹ᵁ U) (e2 : W₁ ≤ f ⁻¹ᵁ V₁) (e3 : W ≤ W₁) (e : W ≤ h ⁻¹ᵁ U) (x : Γ(Z, U)) :
    X.presheaf.map (homOfLE e3).op (f.appLE V₁ W₁ e2 (g.appLE U V₁ e1 x)) = h.appLE U W e x := by sorry
