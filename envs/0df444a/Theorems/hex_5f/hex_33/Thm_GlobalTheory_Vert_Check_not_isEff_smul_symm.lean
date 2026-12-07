-- Prove2me | Theorems.hex_5f.hex_33.Thm_GlobalTheory_Vert_Check_not_isEff_smul_symm
-- name    : GlobalTheory.Vert.Check.not_isEff_smul_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:42.918129+00:00
-- url     : https://prove2.me/theorems/5f331ac2-0c82-5f49-b384-39cafb6a3da8
-- title:
--   Check: not is Eff smul symm
-- statement:
--   The Check construction uses the not is Eff smul symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L113-L116

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.Vert.Check.not_isEff_smul_symm {E : Z.X.Modules} (hE : IsVB E 1) {g : O} (hg : g ≠ 0)
    (hm : g ∈ maximalIdeal O) : ¬ IsEff (GenIso.div (GenIso.smul E g hg).symm hE hE).cls := by sorry
