-- Prove2me | Theorems.hex_c9.hex_3b.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_comp
-- name    : GroundTheory.Arith.Abelian.Isogeny.comap_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:36.905226+00:00
-- url     : https://prove2.me/theorems/c93bda66-b2b8-55b1-ae87-a770c2da93ae
-- title:
--   Isogeny: comap comp
-- statement:
--   The Isogeny construction uses the comap comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L243-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L243-L246

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.comap_comp (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    (ψ.comp φ).comap = φ.comap.comp ψ.comap := by sorry
