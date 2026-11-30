-- Prove2me | Theorems.hex_91.hex_43.Thm_LateralTheory_E_HasLimPf_hasLimit_of_affine
-- name    : LateralTheory.E.HasLimPf.hasLimit_of_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:52.349139+00:00
-- url     : https://prove2.me/theorems/9143f055-5588-59b1-8ad9-b3d570958674
-- title:
--   Has Lim Pf: has Limit of affine
-- statement:
--   The Has Lim Pf construction uses the has Limit of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HasLimPf.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HasLimPf.lean#L9-L19

import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Definitions.hex_fb.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_HasLimPf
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
open LateralTheory LateralTheory.E LateralTheory.E.HasLimPf

theorem LateralTheory.E.HasLimPf.hasLimit_of_affine {K : Type} [SmallCategory K] (F : K ⥤ Scheme.{0}) (hF : ∀ k, IsAffine (F.obj k)) :
    HasLimit F := by sorry
