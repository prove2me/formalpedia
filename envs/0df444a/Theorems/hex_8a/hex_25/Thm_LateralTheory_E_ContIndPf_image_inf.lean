-- Prove2me | Theorems.hex_8a.hex_25.Thm_LateralTheory_E_ContIndPf_image_inf
-- name    : LateralTheory.E.ContIndPf.image_inf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:53.321137+00:00
-- url     : https://prove2.me/theorems/8a2518a9-6ae3-5364-ade7-cb88220876ab
-- title:
--   Cont Ind Pf: image inf
-- statement:
--   The Cont Ind Pf construction uses the image inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L61-L69

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}

theorem LateralTheory.E.ContIndPf.image_inf {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f] (A B : Y.Opens) :
    f ''ᵁ (A ⊓ B) = f ''ᵁ A ⊓ f ''ᵁ B := by sorry
