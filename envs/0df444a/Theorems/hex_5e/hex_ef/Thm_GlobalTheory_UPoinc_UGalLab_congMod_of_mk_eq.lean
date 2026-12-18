-- Prove2me | Theorems.hex_5e.hex_ef.Thm_GlobalTheory_UPoinc_UGalLab_congMod_of_mk_eq
-- name    : GlobalTheory.UPoinc.UGalLab.congMod_of_mk_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:19:02.551873+00:00
-- url     : https://prove2.me/theorems/5eef26ea-1471-5eb0-8e5c-ee2357a71498
-- title:
--   UGal Lab: cong Mod of mk eq
-- statement:
--   The UGal Lab construction uses the cong Mod of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L41-L50

import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingGaloisTransportDeeperLevelStatement
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormAutomorphismUnitaryLabellingsStatement
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperUnitaryLevelGaloisActsOnLabels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.UGalLab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}

theorem GlobalTheory.UPoinc.UGalLab.congMod_of_mk_eq {X : Type} [AddCommGroup X] [Module.Free ℤ X] (κ : X ≃+ X) (m d L₁ : ℕ) (hm : m = d * L₁)
    (hd : d ≠ 0) (x : X)
    (h : (QuotientAddGroup.mk (d • x) : ModN m X) = QuotientAddGroup.mk (κ (d • x))) : CongMod L₁ (κ x) x := by sorry
