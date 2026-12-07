-- Prove2me | Theorems.hex_ae.hex_9f.Thm_GlobalTheory_Vert_Check_capDeg_uniformiser_line
-- name    : GlobalTheory.Vert.Check.capDeg_uniformiser_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:49.936965+00:00
-- url     : https://prove2.me/theorems/ae9feb88-365f-5f38-b460-32ce4eb3dea8
-- title:
--   Check: cap Deg uniformiser line
-- statement:
--   The Check construction uses the cap Deg uniformiser line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L151-L158

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB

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

theorem GlobalTheory.Vert.Check.capDeg_uniformiser_line (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
    {ϖ : O} (hϖ : Irreducible ϖ) : ((projSpace O 1).toITh p).capDeg
      (toQ ((projSpace O 1).div ϖ hϖ.ne_zero)) (c1 (formalTwistingSheaf O 1) (ProjSpace.O1_isLB O 1)) =
      1 / ramIdx O p := by sorry
