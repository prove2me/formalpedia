-- Prove2me | Theorems.hex_77.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_HT_ChartRed_isDer_of_isHT
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ChartRed.isDer_of_isHT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:53:16.971674+00:00
-- url     : https://prove2.me/theorems/77ae8d9b-a340-5c8f-b421-f344c8a7c900
-- title:
--   Chart Red: is Der of is HT
-- statement:
--   The Chart Red construction uses the is Der of is HT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartAdic.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartAdic.lean#L180-L188

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_eb.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartAdic
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ChartRed
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {O : Type} [CommRing O] [IsDomain O]
  {y : Spec (CommRingCat.of O) ⟶ S}

theorem GlobalTheory.CompanionTheory.Ar.HT.ChartRed.isDer_of_isHT {p : ℕ} {La : Type} [AddCommGroup La] (X : TorsTower p G y La) {L : Type} [AddCommGroup L]
    [Module O L] (M : LieModel G y L) (n : ℕ) (χ : LevGrp La p n →* Oˣ) (w : Module.Dual O L)
    (h : (X.Γ n).IsHT (X.i n) M (p ^ n) χ w) : X.IsDer M n (fun t => ((χ t : Oˣ) : O)) w := by sorry
