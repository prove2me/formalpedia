-- Prove2me | Theorems.hex_77.hex_41.Thm_GlobalTheory_UPoinc_SuppTrait_lift_i_of_closedPoint
-- name    : GlobalTheory.UPoinc.SuppTrait.lift_i_of_closedPoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:29:42.989828+00:00
-- url     : https://prove2.me/theorems/774149cc-2a9a-5e90-be16-36526f6078a2
-- title:
--   Supp Trait: lift i of closed Point
-- statement:
--   The Supp Trait construction uses the lift i of closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitDivisorSupportNotMemModuliRange.lean#L78-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitDivisorSupportNotMemModuliRange.lean#L78-L125

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_f5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitModuliOfStalkCompleteDVR
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointNotMemAbelianLocusTautologicalBoundar
import Definitions.hex_52.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamification
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitOfClassicalPoint
import Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitDivisorSupportNotMemModuliRange
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.SuppTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.UPoinc.SuppTrait.lift_i_of_closedPoint (C : UCompact Xo c) (V : Type) [CommRing V] [IsLocalRing V] (g : Sp V ⟶ C.Z)
    (hg : g (closedPoint V) ∈ Set.range C.i) : ∃ σ : Sp V ⟶ Xo.XF c, σ ≫ C.i = g := by sorry
