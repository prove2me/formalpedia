-- Prove2me | Theorems.hex_58.hex_0f.Thm_LateralTheory_E_LimIntPf_app_surj
-- name    : LateralTheory.E.LimIntPf.app_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:28.298138+00:00
-- url     : https://prove2.me/theorems/580f61e8-b803-505b-ad01-b92d34770a83
-- title:
--   Lim Int Pf: app surj
-- statement:
--   The Lim Int Pf construction uses the app surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L15-L46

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

theorem LateralTheory.E.LimIntPf.app_surj {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i k : J} (f : i ⟶ k), IsAffineHom (D.map f)] (hC : ∀ {i k : J} (f : i ⟶ k), IsClosedImmersion (D.map f))
    (j : J) (U : (D.obj j).Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((c.π.app j).app U) := by sorry
