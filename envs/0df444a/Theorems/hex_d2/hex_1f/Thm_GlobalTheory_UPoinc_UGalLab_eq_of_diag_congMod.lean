-- Prove2me | Theorems.hex_d2.hex_1f.Thm_GlobalTheory_UPoinc_UGalLab_eq_of_diag_congMod
-- name    : GlobalTheory.UPoinc.UGalLab.eq_of_diag_congMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:19:51.079971+00:00
-- url     : https://prove2.me/theorems/d21f6c93-4e3e-5551-a81f-d6ad14f2d321
-- title:
--   UGal Lab: eq of diag cong Mod
-- statement:
--   The UGal Lab construction uses the eq of diag cong Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperUnitaryLevelGaloisActsOnLabels.lean#L59-L77

import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingGaloisTransportDeeperLevelStatement
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormAutomorphismUnitaryLabellingsStatement
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperUnitaryLevelGaloisActsOnLabels
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem GlobalTheory.UPoinc.UGalLab.eq_of_diag_congMod (T : UTrait Xo cf) (κ : T.P.D.toPre.X ≃+ T.P.D.toPre.X)
    (hd : ∀ x, T.be (κ x) (κ x) = T.be x x) (L : ℕ) (hL : 3 ≤ L) (hc : ∀ x, CongMod L (κ x) x) (x : T.P.D.toPre.X) :
    κ x = x := by sorry
