-- Prove2me | Theorems.hex_91.hex_da.Thm_GroundTheory_Arith_Abelian_Isogeny_mulIsogeny_val
-- name    : GroundTheory.Arith.Abelian.Isogeny.mulIsogeny_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:40:53.950136+00:00
-- url     : https://prove2.me/theorems/91dabb5f-d4f3-5095-979d-485bfcfe84fe
-- title:
--   Isogeny: mul Isogeny val
-- statement:
--   The Isogeny construction uses the mul Isogeny val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L236-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L236-L236

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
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
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
omit [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.Isogeny.mulIsogeny_val (n : ℤ) (hn : n ≠ 0) : (mulIsogeny E n hn).1 = n • genericPoint E := by sorry
