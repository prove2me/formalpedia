-- Prove2me | Theorems.hex_d2.hex_b2.Thm_GlobalTheory_Vert_Check_vDeg_symm
-- name    : GlobalTheory.Vert.Check.vDeg_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:44.929585+00:00
-- url     : https://prove2.me/theorems/d2b2ca53-9e0c-54c0-925d-325331f90426
-- title:
--   Check: v Deg symm
-- statement:
--   The Check construction uses the v Deg symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L68-L74

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}

theorem GlobalTheory.Vert.Check.vDeg_symm (D D' : Z.VDivZ) (Q : PicSym Z.X) :
    Z.vDeg D (firstChernPic (Z.vCls D') * Q) = Z.vDeg D' (firstChernPic (Z.vCls D) * Q) := by sorry
